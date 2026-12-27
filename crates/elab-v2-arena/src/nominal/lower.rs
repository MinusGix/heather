use crate::*;
use super::*;

impl Elab<'_, '_> {
    pub(crate) fn corec(
        &mut self,
        path: &[s::Name],
        init: Index,
        fields: &[s::Node<s::Field>],
        goal: E,
        d: usize,
    ) -> Result<E> {
        let goal = self.a.whnf(self.module, goal, d)?;
        let (Global(id, ls), args) = self.a.head_args(goal) else {
            return Err("expected coinductive".into());
        };
        let family = self.module.families.get(&id).ok_or("unknown coinductive")?;
        ensure(
            family.co
                && path.len() == 1
                && self.module.denotes(self.ast[path[0].kind], id)
                && fields.len() == family.projections.len()
                && args.len() >= family.indices,
            "wrong corecursor",
        )?;
        if self.module.record_info {
            self.note_path_global(path, id);
        }
        let (params, indices) = args.split_at(args.len() - family.indices);
        let domains = self
            .a
            .index_domains(self.module, id, ls, params, family.indices)?;
        let (init, state) = self.infer(init, d)?;
        let level = self.carrier_level(state, d)?;
        let state_type = self.a.shift(state, family.indices as u32)?;
        let state = self.a.bind(&domains, state_type)?;
        let rec = self.a.levels.rec(family.rec, ls, level)?;
        let r = self.a.put(rec)?;
        let r = self.a.apply(r, params)?;
        let mut r = self.a.put(App(r, state))?;
        for (pos, name) in family.projections.iter().enumerate() {
            let field = fields
                .iter()
                .find(|f| self.ast[f.kind.name.kind] == name)
                .ok_or("missing observation")?;
            if self.module.record_info {
                self.note_member(field.kind.name.span, id);
            }
            // A plain observation is independent of its target. Its
            // codomain under that binder also works under a state binder.
            let proj = id + 1 + pos as u32;
            let mut result = self.a.fields(self.module, proj, ls, params)?;
            for _ in &domains {
                let Pi(_, rest) = self.a.get(result) else { return Err("index arity".into()) };
                result = rest;
            }
            let Pi(_, cod) = self.a.get(result) else { return Err("observation arity".into()) };
            let cod = if self.module.observations[&proj].1 {
                self.a.shift(state_type, 1)?
            } else { cod };
            let mut expected = self.a.put(Pi(state_type, cod))?;
            for &(_, dom) in domains.iter().rev() {
                expected = self.a.put(Pi(dom, expected))?;
            }
            let step = self.check(field.kind.value, expected, d)?;
            r = self.a.put(App(r, step))?;
        }
        let r = self.a.apply(r, indices)?;
        self.a.put(App(r, init))
    }
    pub(crate) fn project(&mut self, x: E, ty: E, name: &str) -> Result<(E, E)> {
        self.a.projection(self.module, x, ty, name)
    }

    /// `⟨a, b, c⟩`, a value of a type with one constructor. What is left over
    /// for the last field builds that field in the same way.
    pub(crate) fn anonymous(&mut self, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let ty = self.a.built(self.module, goal, d)?;
        if let Sigma(a, b) = self.a.get(ty) && args.len() > 1 {
            let x = self.check(args[0].kind.value, a, d + 1)?;
            let b = self.a.supply(self.module, b, x)?;
            let y = if args.len() == 2 { self.check(args[1].kind.value, b, d + 1)? } else { self.anonymous(&args[1..], b, d + 1)? };
            return self.a.put(Pair(goal, x, y))
        }
        let (head, params) = self.a.head_args(ty);
        let family = if let Global(id, _) = head { self.module.families.get(&id) } else { None };
        let (Global(_, ls), Some(family)) = (head, family.filter(|f| f.ctors.len() == 1 && f.indices == 0)) else {
            let ty = self.format_local(ty, self.ctx.len());
            return Err(tactics::err(format!("`⟨…⟩` builds a type with one constructor, and `{ty}` isn't one")))
        };
        let (ctor, fields) = (family.first_ctor, family.ctors[0].fields);
        ensure(args.len() == fields || fields > 0 && args.len() > fields, "wrong number of values in `⟨…⟩`")?;
        let mut rest = self.a.fields(self.module, ctor, ls, &params)?;
        let head = self.a.put(Global(ctor, ls))?;
        let mut x = self.a.apply(head, &params)?;
        for i in 0..fields {
            rest = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
            let field = if i + 1 == fields && args.len() > fields { self.anonymous(&args[i..], dom, d + 1)? }
                else { self.argument(args[i].kind.value, (dom, cod.into()), d + 1)? };
            x = self.a.put(App(x, field))?;
            rest = self.a.supply(self.module, cod, field)?;
        }
        Ok(x)
    }

    /// `Ring { zero: 0, add: plus, … }`, where the expected type says which
    /// `Ring`. Some fields may come from parents: each parent is built from its
    /// own fields, or found if none are given.
    pub(crate) fn known_literal(&mut self, h: Index, args: &[s::Node<s::Arg>], goal: E, d: usize) -> Result<Option<E>> {
        let X::Path(path) = &self.ast[h].kind else { return Ok(None) };
        let name = path.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
        let Some(id) = self.module.lookup(&name) else { return Ok(None) };
        let Some(f) = self.module.families.get(&id).filter(|f| f.eta) else { return Ok(None) };
        let inherits = |a: &s::Node<s::Arg>| a.kind.name.is_some_and(|n| {
            let key = self.ast[n.kind];
            !f.projections.iter().chain(&f.params).any(|p| p == key) && self.module.parent_with(f, key).is_some()
        });
        if args.iter().any(|a| a.kind.name.is_none()) { return Ok(None) }
        let own = |a: &s::Node<s::Arg>| a.kind.name.is_some_and(|n| f.projections.iter().any(|p| p == self.ast[n.kind]));
        if !args.iter().any(inherits) && !(f.class && args.iter().all(own) && self.a.unsolved(goal)? == 0) { return Ok(None) }
        let ty = self.a.whnf(self.module, goal, d)?;
        if !matches!(self.a.head_of(ty), Global(found, _) if found == id) { return Ok(None) }
        if self.module.record_info {
            self.note_path_global(path, id);
        }
        self.fields_of(args, ty, d).map(Some)
    }

    /// A value of a structure from its fields, all of them named.
    pub(crate) fn fields_of(&mut self, args: &[s::Node<s::Arg>], ty: E, d: usize) -> Result<E> {
        let mut seen = heather_k1::hash::HashSet::default();
        for n in args.iter().filter_map(|a| a.kind.name) {
            ensure(seen.insert(self.ast[n.kind]), "duplicate field")
                .map_err(|_| tactics::err(format!("duplicate field `{}`", self.ast[n.kind])).at(n.span))?;
        }
        self.fill_fields(&args.iter().collect::<Vec<_>>(), ty, d)
    }

    pub(crate) fn fill_fields(&mut self, args: &[&s::Node<s::Arg>], ty: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let (Global(id, ls), mut values) = self.a.head_args(ty) else { return Err("expected struct".into()) };
        let f = self.module.families.get(&id).ok_or("unknown struct")?;
        let ctor = f.constructor()?;
        let mut own: Vec<Option<Index>> = vec![None; f.projections.len()];
        let mut inherited: Vec<Vec<&s::Node<s::Arg>>> = vec![vec![]; f.parents.len()];
        for &arg in args {
            let name = arg.kind.name.ok_or("expected a field name")?;
            let key = self.ast[name.kind];
            if let Some(i) = f.projections.iter().position(|p| p == key) {
                if self.module.record_info {
                    self.note_member(name.span, id);
                }
                own[i] = Some(arg.kind.value);
            } else if let Some(i) = self.module.parent_with(f, key) {
                inherited[i].push(arg);
            } else {
                return Err(tactics::err(format!("unknown field `{key}`")).at(name.span));
            }
        }
        let mut rest = self.a.fields(self.module, ctor, ls, &values)?;
        for (i, field) in f.projections.iter().enumerate() {
            rest = self.a.whnf(self.module, rest, d)?;
            let Pi(dom, cod) = self.a.get(rest) else { return Err("missing field".into()) };
            let parts = inherited.get(i).map_or(&[][..], Vec::as_slice);
            let default = self.module.defaults.get(&ctor).and_then(|ps| ps.get(f.params.len() + i)).and_then(|p| p.value);
            let value = if let Some(value) = own[i] {
                if let Some(name) = parts.first().and_then(|a| a.kind.name) {
                    return Err(tactics::err(format!("`{}` is part of `{field}`", self.ast[name.kind])).at(name.span));
                }
                self.argument(value, (dom, cod.into()), d + 1)?
            } else if !parts.is_empty() {
                self.fill_fields(parts, dom, d + 1)?
            } else if f.class && i < f.parents.len() {
                self.defer(dom)?
            } else if let Some(default) = default {
                let default = self.a.import(self.module, default, ls, d)?;
                self.a.default_after(default, &values)?
            } else {
                return Err(tactics::err(format!("missing required field `{field}`")));
            };
            values.push(value);
            rest = self.a.supply(self.module, cod, value)?;
        }
        let head = self.a.put(Global(ctor, ls))?;
        self.a.apply(head, &values)
    }
}

impl Module {
    /// Which parent field leads to an inherited field, taking the shortest path first.
    pub(crate) fn parent_with(&self, f: &Family, key: &str) -> Option<usize> {
        let mut queue: std::collections::VecDeque<_> = f.parents.iter().copied().enumerate().collect();
        let mut seen = heather_k1::hash::HashSet::default();
        while let Some((first, id)) = queue.pop_front() {
            if !seen.insert(id) { continue }
            let f = &self.families[&id];
            if f.projections.iter().any(|s| s == key) { return Some(first) }
            queue.extend(f.parents.iter().map(|&p| (first, p)));
        }
        None
    }
}

impl Elab<'_, '_> {
    /// Refuse a parent that brings a class which an earlier one brings too. The
    /// new class would have two of it, say two unrelated `≈`.
    pub(crate) fn one_of_each(&mut self, first: usize) -> Result<()> {
        let last = self.ctx.len() - 1;
        if first == last { return Ok(()) }
        let parts = |el: &Self, i: usize| {
            let Global(id, _) = el.a.head_args(el.ctx[i].1).0 else { return (0, vec![]) };
            let (mut parts, mut at) = (vec![id], 0);
            while let Some(f) = parts.get(at).map(|id| &el.module.families[id]) {
                for &part in &f.parents { if !parts.contains(&part) { parts.push(part); } }
                at += 1;
            }
            (id, parts)
        };
        let (new, brought) = parts(self, last);
        for i in first..last {
            let (old, given) = parts(self, i);
            for &part in brought.iter().filter(|part| given.contains(part)) {
                // The same class about another relation is a different thing.
                let mut found = vec![];
                for (i, whole) in [(i, old), (last, new)] {
                    let x = self.a.put(Var((last - i) as u32))?;
                    let ty = self.a.shift(self.ctx[i].1, (last - i + 1) as u32)?;
                    if whole == part { found.push(ty); }
                    else if let Some((_, ty)) = self.a.inherited(self.module, x, ty, |id, _| id == part)? { found.push(ty); }
                }
                let [a, b] = found[..] else { continue };
                match self.a.attempt(self.module, a, b, false) {
                    Ok(()) => {}
                    Err(e) if e.is_resource_error() => return Err(e),
                    Err(_) => continue,
                }
                let name = |id: u32| self.module.families[&id].owner.as_str();
                let advice = if part == new { String::new() } else { format!(". `{0}` can need one instead: `class {0}<A: {1}>`", name(new), name(part)) };
                return Err(tactics::err(format!("`{}` and `{}` each bring their own `{}`{advice}", name(old), name(new), name(part))))
            }
        }
        Ok(())
    }
}

impl Arena {
    // Parents precede their children in the checked prefix. Visit each
    // inherited dictionary at most once, taking the shortest path first.
    pub(crate) fn inherited(&mut self, module: &Module, x: E, ty: E,
        matches: impl Fn(u32, &Family) -> bool) -> Result<Option<(E, E)>> {
        let mut queue = std::collections::VecDeque::from([(x, ty)]);
        let mut seen = heather_k1::hash::HashSet::default();
        while let Some((x, ty)) = queue.pop_front() {
            let Global(id, _) = self.head_of(ty) else { continue };
            let Some(f) = module.families.get(&id) else { continue };
            for (parent, field) in f.parents.iter().zip(&f.projections) {
                self.tick(0)?;
                if !seen.insert(*parent) { continue }
                let pair = self.projection(module, x, ty, field)?;
                if matches(*parent, &module.families[parent]) { return Ok(Some(pair)) }
                queue.push_back(pair);
            }
        }
        Ok(None)
    }

    pub(crate) fn projection(&mut self, module: &Module, x: E, ty: E, name: &str) -> Result<(E, E)> {
        let (Global(id, ls), args) = self.head_args(ty) else {
            return Err("expected struct".into());
        };
        let family = module.families.get(&id).ok_or("unknown struct")?;
        let pos = family
            .projections
            .iter()
            .position(|f| f == name)
            .ok_or("unknown field")?;
        let proj = id + if family.co { 1 } else { 2 } + pos as u32;
        let t = self.fields(module, proj, ls, &args)?;
        let Pi(_, cod) = self.get(t) else { return Err("projection arity".into()) };
        let p = self.put(Global(proj, ls))?;
        let p = self.apply(p, &args)?;
        Ok((self.put(App(p, x))?, self.sub(cod, x)?))
    }
}

impl Family {
    /// The constructor for `true` or `false`, of a family known to be a `Bool`.
    pub(crate) fn two_valued(&self, yes: bool) -> u32 {
        let first = ["true", "True"].contains(&&*self.ctors[0].name);
        self.first_ctor + u32::from(first != yes)
    }
}

pub(crate) struct StateShape {
    /// Whether `false`, `Nil` or `None` is declared first.
    pub base_first: bool,
    pub element: Option<E>,
    pub option: bool,
}

impl Elab<'_, '_> {
    // Validate the whole shape before using a user-defined family as a fold.
    pub(crate) fn state_shape(&mut self, ty: E, sequence: bool) -> Result<StateShape> {
        let (head, args) = self.a.head_args(ty);
        let Global(id, ls) = head else { return Err("expected List, Option or Bool".into()) };
        let f = self.module.families.get(&id).ok_or("expected inductive")?;
        let name = f.owner.rsplit("::").next().unwrap();
        let option = sequence && name == "Option";
        let (family, base, step, error) = if option {
            ("Option", "None", "Some", "expected Option with None and Some")
        } else if sequence {
            ("List", "Nil", "Cons", "expected List with Nil and Cons")
        } else if f.named_constructor("false").is_some() {
            ("Bool", "false", "true", "expected Bool with false and true")
        } else {
            ("Bool", "False", "True", "expected Bool with False and True")
        };
        ensure(name == family && f.members == 1 && !f.co && f.indices == 0
            && args.len() == f.params.len() && f.ctors.len() == 2, error)?;
        let first = f.ctors[0].name == base;
        let empty = &f.ctors[usize::from(!first)];
        let full = &f.ctors[usize::from(first)];
        ensure(empty.name == base && empty.fields == 0 && full.name == step, error)?;
        let element = if sequence {
            ensure(if option { full.fields == 1 && full.children.is_empty() }
                else { full.fields == 2 && full.children == [(1, 0, 0)] }, error)?;
            let signature = self.a.fields(self.module, f.first_ctor + u32::from(first), ls, &args)?;
            let Pi(dom, _) = self.a.get(signature) else { return Err(error.into()) };
            Some(dom)
        } else {
            ensure(full.fields == 0, error)?;
            None
        };
        Ok(StateShape { base_first: first, element, option })
    }

    /// The recursor of such a family, with the same result for every value.
    pub(crate) fn state_elim(&mut self, ty: E, result: E, d: usize) -> Result<E> {
        let body = self.a.shift(result, 1)?;
        let level = self.carrier_level(result, d)?;
        self.state_elim_over(ty, body, level)
    }

    /// The same with a result that depends on the value.
    pub(crate) fn state_elim_over(&mut self, ty: E, motive: E, level: u32) -> Result<E> {
        let (Global(id, ls), args) = self.a.head_args(ty) else { return Err("expected inductive".into()) };
        let rec = self.a.levels.rec(self.module.families[&id].rec, ls, level)?;
        self.a.recursor(rec, &args, ty, motive)
    }
}

// Recover the original block on demand. Constructor signatures retain
// field domains, and recursive applications identify their member.
impl Module {
    /// The entries of the block that starts at `first`.
    pub(crate) fn block_entries(&self, first: u32) -> std::ops::Range<u32> {
        let f = &self.families[&first];
        // A record ends with its projections, and other types with their recursors.
        if f.eta { return first..(first + 2..).find(|id| !self.observations.contains_key(id)).unwrap() }
        first..self.families[&(first + f.members - 1)].rec + 1
    }

    pub(crate) fn nominal_block(&self, first: u32) -> k::Result<k::Decl> {
        use k::Node::*;
        let f = &self.families[&first];
        let p = f.params.len();
        let univ_params = self.arity(first);
        let signature = |id| self.db.borrow().export(self.db.borrow().decl_type(id)?);
        let split = |mut t: k::Expr, n| {
            let mut domains = vec![];
            while let Pi(a, b) = &*t && domains.len() < n {
                domains.push(a.clone());
                t = b.clone();
            }
            (domains, t)
        };
        let field = |ty: k::Expr| {
            let (tele, target) = split(ty.clone(), usize::MAX);
            let (head, mut args) = target.spine();
            if let Const(id, _) = **head && (first..first+f.members).contains(&id) {
                k::FieldDecl::Rec { member: (id-first) as u16, tele, indices: args.split_off(p) }
            } else { k::FieldDecl::Plain(ty) }
        };
        let mut members = vec![];
        let params = split(signature(first)?, p).0;
        for id in first..first+f.members {
            let family = &self.families[&id];
            let (mut domains, result) = split(signature(id)?, usize::MAX);
            let indices = domains.split_off(p);
            let Sort(level) = &*result else { return Err(k::Error::InvalidBlock) };
            let sort = level.clone();
            if family.co {
                let mut fields = vec![];
                for proj in first+1..family.rec {
                    let (_, ty) = split(signature(proj)?, p+indices.len()+1);
                    // Remove the projection's unused target binder.
                    fields.push(field(k::Fuel::new(GAS).sub(&ty, &Nat.expr())?));
                }
                return Ok(k::Decl::CoInd(k::CoIndDecl { univ_params, params, indices, sort, fields }));
            }
            let mut ctors = vec![];
            for i in 0..family.ctors.len() {
                let (domains, target) = split(signature(family.first_ctor+i as u32)?, usize::MAX);
                let fields = domains.into_iter().skip(p).map(field).collect();
                let result_indices = target.spine().1.split_off(p);
                ctors.push(k::CtorDecl { fields, result_indices });
            }
            members.push(k::IndDecl { indices, sort, ctors });
        }
        Ok(k::Decl::IndBlock(k::IndBlock { eta: f.eta, univ_params, params, members }))
    }
}

impl solve::Arena {
    /// A value made of constructors as a pattern, with `_` for the rest of it.
    #[cold]
    pub(crate) fn pattern_of(&self, module: &Module, x: E) -> String {
        let (mut x, mut over) = (x, 0u64);
        while let Succ(inner) = self.get(x) { (x, over) = (inner, over + 1); }
        let number = match self.get(x) { Zero => Some(0), Lit(n) => Some(n), _ => None };
        if let Some(n) = number.and_then(|n| n.checked_add(over)) { return n.to_string() }
        if over > 0 { return format!("_ + {over}") }
        let parts = |xs: &[E]| xs.iter().map(|&x| self.pattern_of(module, x)).collect::<Vec<_>>().join(", ");
        if let Pair(_, a, b) = self.get(x) { return format!("({})", parts(&[a, b])) }
        let (Global(id, _), args) = self.head_args(x) else { return "_".into() };
        let Some(family) = module.built_by(id) else { return "_".into() };
        let f = &module.families[&family];
        let ctor = &f.ctors[(id - f.first_ctor) as usize];
        let args = &args[f.params.len().min(args.len())..];
        match (&*f.owner, &*ctor.name, args) {
            ("List", "Nil", _) => "[]".into(),
            ("List", "Cons", &[first, rest]) => match &*self.pattern_of(module, rest) {
                "[]" => format!("[{}]", parts(&[first])),
                "_" => format!("[{}, .._]", parts(&[first])),
                more => format!("[{}, {}", parts(&[first]), more.trim_start_matches('[')),
            },
            _ if f.ctors.len() == 1 => format!("⟨{}⟩", parts(args)),
            (_, name, []) => name.into(),
            (_, name, _) => format!("{name}({})", parts(args)),
        }
    }
}
