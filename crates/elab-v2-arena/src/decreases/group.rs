//! Functions that call each other, and theorems whose proofs do.
//!
//! ```heather
//! fn even(n: Nat) → Bool { match n { Zero => true, Succ(k) => odd(k) } }
//! fn odd(n: Nat) → Bool { match n { Zero => false, Succ(k) => even(k) } }
//! ```
//!
//! They are one function, `even#all`, which takes the arguments of any of them.
//! Those have a type of their own, with a constructor for each member:
//!
//! ```text
//! inductive even::#arguments { even(n: Nat), odd(n: Nat) }
//!
//! even#all : (w: even::#arguments) → Result(w)
//! even#all(even(n)) = match n { Zero => true, Succ(k) => even#all(odd(k)) }
//! even#all(odd(n)) = match n { Zero => false, Succ(k) => even#all(even(k)) }
//! ```
//!
//! So `odd(n)` is `even#all(odd(n))`, and its equation is that of `even#all`
//! there. `Result` is also a `match` on `w`, which is [Group::choose].
//!
//! If every call is on a part of a parameter, as here, the recursors of the
//! types can compute `even#all` ([parts]). Otherwise a number has to get
//! smaller at each call. This measure is another `match` on `w`, and
//! everything after that is as for one function.
//!
//! With a measure, a call can also hand on the same number, as long as that can't go on forever:
//! a parser for expressions calls the one for terms on the same text. The members
//! get ranks then, and what gets smaller is the number first and the rank second.
use super::*;
use super::super::{Arena, nominal::{Member as Type, Shape}};
use std::cell::RefCell;

pub(in crate) struct Member<'a> {
    pub header: &'a s::Header,
    /// With the namespaces around it.
    pub name: String,
    /// The parameters and what the function gives back, as one type.
    pub ty: E,
    pub lends: Option<Lends>,
    root: s::DeclId,
    body: Index,
    pub params: Vec<(Option<s::SymId>, E)>,
    pub ret: E,
    /// What gets smaller, if a number has to.
    measure: Option<E>,
}

pub(in crate) struct Group<'a> {
    pub members: Vec<Member<'a>>,
    pub theorem: bool,
    /// The type of the arguments, its first constructor and its recursor, all at
    /// these universes.
    arguments: E,
    pub first_ctor: u32,
    rec: u32,
    universes: u32,
    /// The universe of that type, and that of the results.
    level: u32,
    pub result: u32,
    /// How much a rank counts for each member. Empty if every call has a smaller number.
    ranks: Vec<usize>,
    /// The order of the measures, if they are no numbers.
    by: Option<By>,
    /// The calls that keep the number, by caller and callee. They need ranks.
    level_calls: RefCell<Vec<(usize, usize)>>,
}

impl Member<'_> {
    /// The types of the parameters, each under those before it.
    pub fn domains(&self) -> Vec<E> { self.params.iter().map(|p| p.1).collect() }

    /// A function of the parameters.
    fn abstracted(&self, a: &mut Arena, mut x: E) -> Result<E> {
        for &(_, dom) in self.params.iter().rev() { x = a.put(S::Lam(dom, x))?; }
        Ok(x)
    }
}

impl Group<'_> {
    /// `match w { … }` with a function of its arguments for each member. `goal`
    /// is the type, under a variable for `w`, and `level` its universe.
    fn choose(&self, a: &mut Arena, goal: E, level: u32, arms: &[E], w: E) -> Result<E> {
        let rec = a.levels.rec(self.rec, self.universes, level)?;
        let (rec, motive) = (a.put(rec)?, a.put(S::Lam(self.arguments, goal))?);
        let args = [&[motive], arms, &[w]].concat();
        a.apply(rec, &args)
    }

    /// What a member gives back for the arguments `w`.
    fn result_at(&self, a: &mut Arena, w: E) -> Result<E> {
        let (sort, level) = (a.put(S::Sort(self.result))?, a.levels.add(self.result, 1)?);
        let arms = self.members.iter().map(|m| m.abstracted(a, m.ret)).collect::<Result<Vec<_>>>()?;
        self.choose(a, sort, level, &arms, w)
    }

    /// What gets smaller in a call. Without ranks that is the measure.
    fn measure_at(&self, a: &mut Arena, ops: Option<[u32; 2]>, w: E) -> Result<E> {
        let mut arms = vec![];
        for (i, m) in self.members.iter().enumerate() {
            let x = self.ranked(a, ops, i, m.measure.ok_or(NO_MEASURE)?)?;
            arms.push(m.abstracted(a, x)?);
        }
        self.choose(a, self.by.map_or(E::NAT, |by| by.of), 0, &arms, w)
    }

    /// `x * members + rank`, with the operations `+` and `*`.
    fn ranked(&self, a: &mut Arena, ops: Option<[u32; 2]>, which: usize, x: E) -> Result<E> {
        let Some(&rank) = self.ranks.get(which) else { return Ok(x) };
        let [add, mul] = ops.ok_or(omega::MISSING_ARITHMETIC)?;
        let (add, mul) = (a.put(S::Global(add, 0))?, a.put(S::Global(mul, 0))?);
        let (count, rank) = (a.put(S::Lit(self.members.len() as u64))?, a.put(S::Lit(rank as u64))?);
        let x = a.apply(mul, &[x, count])?;
        a.apply(add, &[x, rank])
    }

    /// The measure in what [Self::ranked] makes.
    fn unranked(&self, a: &Arena, x: E) -> E {
        if self.ranks.is_empty() { return x }
        let S::App(sum, _) = a.get(x) else { return x };
        let S::App(_, product) = a.get(sum) else { return x };
        let S::App(inner, _) = a.get(product) else { return x };
        if let S::App(_, x) = a.get(inner) { x } else { x }
    }

    /// The arguments of a member as one value.
    pub fn packed(&self, a: &mut Arena, which: usize, args: &[E]) -> Result<E> {
        let ctor = a.put(S::Global(self.first_ctor + which as u32, self.universes))?;
        a.apply(ctor, args)
    }

    /// A callback for any member. If `here` is given, a measure in the
    /// context, then what it is called with is smaller than that.
    fn callback(&self, a: &mut Arena, here: Option<(Smaller, E)>) -> Result<E> {
        let w = a.put(S::Var(0))?;
        let out = self.result_at(a, w)?;
        let Some((Smaller { less: lt, ops }, here)) = here else { return a.put(S::Pi(self.arguments, out)) };
        let measure = self.measure_at(a, ops, w)?;
        let here = a.shift(here, 1)?;
        let less = a.apply(lt, &[measure, here])?;
        let out = a.shift(out, 1)?;
        let out = a.put(S::Pi(less, out))?;
        a.put(S::Pi(self.arguments, out))
    }

    /// Ranks for which every call that keeps the number goes to a lower one.
    fn ranks_for(&self, calls: &[(usize, usize)]) -> Option<Vec<usize>> {
        let n = self.members.len();
        let mut ranks = vec![0; n];
        for _ in 0..n {
            let before = ranks.clone();
            for &(from, to) in calls { ranks[from] = ranks[from].max(ranks[to] + 1); }
            if ranks == before { return Some(ranks) }
        }
        None
    }
}

/// What says that a measure is smaller, and `+` and `*` for the ranks if they are there.
#[derive(Clone, Copy)]
struct Smaller { less: E, ops: Option<[u32; 2]> }

/// Some call isn't on a part of a parameter, and no measure is given.
pub(in crate) const NO_MEASURE: &str = "these functions need a measure";

/// `a`, `b` and `c`, each as code.
fn listed<'n>(names: impl Iterator<Item = &'n str>) -> String {
    let names: Vec<_> = names.map(|n| format!("`{n}`")).collect();
    match names.split_last() {
        Some((last, rest)) if !rest.is_empty() => format!("{} and {last}", rest.join(", ")),
        _ => names.concat(),
    }
}

/// The operations `+` and `*`, if the arithmetic is there.
fn operations(module: &Module) -> Option<[u32; 2]> { module.operations().map(|ops| [ops[0], ops[1]]) }

impl Elab<'_, '_> {
    /// Call a member, given the callback and the arguments. With a measure, prove
    /// that it gets smaller, or that it stays and the rank does.
    pub(super) fn call_member(&mut self, group: &Group<'_>, which: usize, ((f, ty), args): ((E, E), &[E]),
        failed: &dyn Fn(Box<Error>) -> Box<Error>, d: usize) -> Result<E>
    {
        let ops = operations(self.module);
        let own = self.measured.and_then(|m| group.members.iter().position(|g| std::ptr::eq(g.header, m.header))).ok_or("expected a member")?;
        let w = group.packed(self.a, which, args)?;
        let Some(measure) = group.members[which].measure else { return self.a.put(S::App(f, w)) };
        let ty = self.a.whnf(self.module, ty, d)?;
        let S::Pi(_, rest) = self.a.get(ty) else { return Err("expected a callback".into()) };
        let rest = self.a.sub(rest, w)?;
        let S::Pi(goal, _) = self.a.get(rest) else { return Err("expected a callback".into()) };
        let S::App(less, old) = self.a.get(goal) else { return Err("expected an order".into()) };
        let S::App(lt, _) = self.a.get(less) else { return Err("expected an order".into()) };
        if group.by.is_some() {
            let goal = self.a.zonk(goal)?;
            let proof = self.goes_down(goal, group.by, d).map_err(failed)?;
            return self.a.apply(f, &[w, proof])
        }
        let new = self.a.instantiate(measure, args)?;
        // The numbers alone, which any message is about.
        let before = group.unranked(self.a, old);
        let after = self.a.put(S::Succ(before))?;
        let (smaller, no_larger) = (self.a.apply(lt, &[new, before])?, self.a.apply(lt, &[new, after])?);
        let ranked = group.ranked(self.a, ops, which, new)?;
        let goal = self.a.apply(lt, &[ranked, old])?;
        let goal = self.a.zonk(goal)?;
        let proof = match self.undoing(|r| r.is_err(), |el| el.decrease(goal, d))? {
            Ok(proof) => proof,
            Err(e) if e.is_resource_error() || e.wants_more() => return Err(failed(e)),
            Err(e) if group.ranks.is_empty() => {
                if own == which { return Err(failed(e)) }
                let proof = self.decrease(no_larger, d).map_err(|_| failed(e))?;
                group.level_calls.borrow_mut().push((own, which));
                proof
            }
            Err(e) => {
                let alone = if group.ranks[which] < group.ranks[own] { no_larger } else { smaller };
                let alone = self.a.zonk(alone)?;
                return Err(failed(self.decrease(alone, d).err().unwrap_or(e)))
            }
        };
        self.a.apply(f, &[w, proof])
    }
}

/// How to write the calls of the shared function as calls of the members.
struct Unpack {
    /// The shared function, the first member and the first constructor.
    all: u32,
    first: u32,
    first_ctor: u32,
    universes: u16,
    members: usize,
}

impl Unpack {
    /// The right side of the shared equation, for the arguments `w` of one member.
    fn right_side(&self, whole: &KE, which: usize, w: &KE) -> Result<KE> {
        let x = k::Fuel::new(GAS).sub(whole, w)?;
        let x = walk::head_beta(&x)?;
        let (head, args) = x.spine();
        let at = self.members + 1;
        ensure(matches!(**head, Const(..)) && args.len() > at, "expected a choice between the members")?;
        let arm = args[1 + which].apps(args[at].spine().1).apps(args[at + 1..].iter().cloned());
        self.unpacked(&walk::head_beta(&arm)?)
    }

    fn unpacked(&self, t: &KE) -> Result<KE> {
        if let App(f, w) = &**t && matches!(**f, Const(id, _) if id == self.all)
            && let (Const(ctor, _), args) = { let (h, args) = w.spine(); (&**h, args) }
            && let Some(which) = ctor.checked_sub(self.first_ctor).filter(|&i| (i as usize) < self.members)
        {
            let args = args.iter().map(|x| self.unpacked(x)).collect::<Result<Vec<_>>>()?;
            return Ok(own(self.first + which, self.universes).apps(args))
        }
        let mut failed = None;
        let mapped = t.map(&mut (), |_, x, _| self.unpacked(x).map_err(|e| { failed = Some(e); k::Error::Mismatch }), |_, l| Ok(l.clone()));
        match failed { Some(e) => Err(e), None => Ok(mapped?.expr()) }
    }
}

impl Module {
    /// Declare functions, or theorems, that call each other.
    #[cold]
    pub(in crate) fn together(&mut self, ast: &s::Ast<'_>, ids: &[s::DeclId], accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let theorem = matches!(ast[ids[0]].kind.item, s::Item::Theorem(..));
        let mut names = vec![];
        for &id in ids {
            let (s::Item::Fn(h, ..) | s::Item::Theorem(h, ..)) = &ast[id].kind.item else { return Err("expected a function".into()) };
            ensure(!ast[id].kind.instance, "an instance can't be part of a recursion with others")?;
            names.push(self.around(ast, id, |m| m.measured_name(ast, h, theorem))?);
        }
        // Without ranks first. The calls that need them show which.
        let mut ranks = vec![];
        let measured = ids.iter().all(|&id| measure_for(ast, id).is_some());
        let batch = loop {
            let mut again = None;
            let made = self.publish_measured(accept, measured, |module, means| {
                let made = module.elaborate_group(ast, ids, &names, theorem, &ranks, means, scratch)?;
                made.map_err(|found| { again = Some(found); "ranks".into() })
            });
            match again { Some(found) => ranks = found, None => break made? }
        };

        let Batch { first, universes, .. } = batch;
        let count = names.len() as u32;
        // `f#all#step`, `f#all`, `f#all#agrees` and `f#all_eq` come first, or only `f#all`.
        let shared = format!("{}#all", names[0]);
        let own = first + if theorem { 1 } else { 4 };
        self.record_params(first..own + if theorem { count } else { 2 * count }, universes);
        if theorem { self.register(&shared, first, vec![]); } else {
            for (i, end) in ["#step", "", "#agrees", "_eq"].into_iter().enumerate() { self.register(&format!("{shared}{end}"), first + i as u32, vec![]); }
            self.equations.insert(first + 1, first + 3);
        }
        let mut hidden = true;
        for ((&id, name), at) in ids.iter().zip(&names).zip(own..) {
            let (s::Item::Fn(h, ret, _) | s::Item::Theorem(h, ret, _)) = &ast[id].kind.item else { unreachable!() };
            let (modes, private) = (modes(ast, h), Self::modifier(ast, id) == Some("priv"));
            hidden &= private;
            if theorem {
                let ty = self.db.borrow().decl_type(at).map_err(|_| "missing theorem")?;
                self.grind.publish(self.db.get_mut(), at, ty);
            } else {
                self.register(&format!("{name}_eq"), at + count, modes.clone());
                self.equations.insert(at, at + count);
                if let Some(lends) = Lends::of(ast, &h.params, *ret) { self.lends.insert(at, lends); }
                self.called.insert(at, crate::Called::of(ast, h));
                if private { self.private.insert(at + count); }
            }
            if private { self.private.insert(at); }
            self.register(name, at, modes);
            self.declare_notation(ast, h, at)?;
            self.around(ast, id, |m| m.mark_spec(ast, id))?;
        }
        if hidden { self.private.extend(first..own); }
        Ok(())
    }

    /// Elaborate a header with its measure, to see whether that is a number.
    pub(in crate) fn reads_measure(&mut self, ast: &s::Ast<'_>, id: s::DeclId, scratch: &mut Scratch) -> Result<()> {
        let (s::Item::Fn(h, ret, _) | s::Item::Theorem(h, ret, _)) = &ast[id].kind.item else { return Err("expected a function".into()) };
        let measure = measure_for(ast, id).ok_or("expected a measure")?;
        let theorem = matches!(ast[id].kind.item, s::Item::Theorem(..));
        let Scratch { arena, ctx, children, .. } = scratch;
        arena.reset();
        ctx.clear();
        children.clear();
        arena.levels.bind(ast, &[h])?;
        self.around(ast, id, |module| Elab::new(ast, module, arena, ctx, children).measured_header(h, theorem, *ret, Some(measure)).map(|_| ()))
    }

    fn arguments_name(first: &str) -> String { format!("{first}::#arguments") }

    /// Whether the parameters of a group have errors, which are known already.
    pub(in crate) fn parameters_failed(&mut self, ast: &s::Ast<'_>, ids: &[s::DeclId]) -> Result<bool> {
        let (s::Item::Fn(h, ..) | s::Item::Theorem(h, ..)) = &ast[ids[0]].kind.item else { return Err("expected a function".into()) };
        let first = self.around(ast, ids[0], |m| Ok(m.qualified(ast[h.name.kind]).into_owned()))?;
        Ok(self.lookup(&Self::arguments_name(&first)).is_none())
    }

    /// Declare the type of the arguments of a group, `f::#arguments`.
    pub(in crate) fn arguments(&mut self, ast: &s::Ast<'_>, root: s::DeclId, members: &[s::DeclId], accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        let s::Item::Inductive(h, _, ctors) = &ast[root].kind.item else { return Err("expected a type".into()) };
        let name = self.qualified(ast[h.name.kind]).into_owned();
        self.fresh(&name)?;
        // The members have namespaces of their own.
        let own = Self::qualifier(ast, root).iter().map(|n| ast[n.kind].len() + 2).sum::<usize>();
        let scope = self.scope.clone();
        self.scope.truncate(scope.len() - own);
        let block = self.arguments_block(ast, members, scratch);
        self.scope = scope;
        let checked = Checked::Block(block?);
        self.settled()?;
        let Checked::Block(block) = &checked else { unreachable!() };
        let range = if self.tactics.as_ref().is_some_and(|s| !s.pending.is_empty()) {
            self.publish(block.univ_params, &[], &checked, GAS, accept)
        } else { self.db.get_mut().add_ind(block, GAS) }.map_err(|e| Error::kernel(e, "K1 rejected the arguments of functions that call each other"))?;
        let ctors = ctors.iter().zip(&block.members[0].ctors).map(|(c, made)| {
            let ctor = ast[c.kind.name.kind].to_owned();
            let labels: Vec<_> = c.kind.params.iter().map(|p| ast[p.kind.name.kind].to_owned()).collect();
            (format!("{name}::{ctor}"), Shape { name: ctor, shared: true, fields: made.fields.len(), labels, children: vec![] })
        }).collect();
        let ty = Type { name, class: false, prop: false, labels: vec![], modes: vec![], parents: vec![], ctors, projections: vec![], defaults: vec![],
            field_defaults: vec![], operators: vec![], hidden: vec![], called: vec![], prop_fields: vec![] };
        self.register_block(range, block, vec![ty], vec![], |_, _, _, _| ());
        accept(checked);
        Ok(())
    }

    fn arguments_block(&mut self, ast: &s::Ast<'_>, members: &[s::DeclId], scratch: &mut Scratch) -> Result<IndBlock> {
        let Scratch { arena, ctx, children, .. } = scratch;
        let mut headers = vec![];
        for &id in members {
            let (s::Item::Fn(h, ..) | s::Item::Theorem(h, ..)) = &ast[id].kind.item else { return Err("expected a function".into()) };
            headers.push(h);
        }
        arena.levels.bind(ast, &headers)?;
        let (mut sort, mut all) = (0, vec![]);
        for (&id, h) in members.iter().zip(headers) {
            let function = matches!(ast[id].kind.item, s::Item::Fn(..));
            self.around(ast, id, |module| {
                ctx.clear();
                let mut el = Elab::new(ast, module, arena, ctx, children);
                let _ = el.header(h, function)?;
                el.resolve()?;
                el.all_filled()?;
                let fields: Vec<_> = el.ctx.iter().map(|c| c.1).collect();
                for &t in fields.iter().rev() {
                    el.ctx.pop();
                    let l = el.carrier_level(t, 0)?;
                    sort = el.a.levels.max(sort, l)?;
                }
                all.push(fields);
                Ok(())
            })?;
        }
        let univ_params = arena.levels.generalize()?;
        arena.finish()?;
        let mut memo = vec![];
        let mut ctors = vec![];
        for fields in all {
            let fields = fields.into_iter().map(|t| {
                let t = arena.zonk(t)?;
                Ok(k1_arena::check::FieldDecl::Plain(arena.export(self, t, &mut memo, 0)?))
            }).collect::<Result<_>>()?;
            ctors.push(k1_arena::check::CtorDecl { fields, result_indices: vec![] });
        }
        let member = k1_arena::check::IndDecl { indices: vec![], sort: arena.levels.closed(sort)?, ctors };
        Ok(IndBlock { eta: false, univ_params, params: vec![], members: vec![member] })
    }

    /// Do something in the namespaces of a member's own name, as for `fn Tree::size`.
    fn around<T>(&mut self, ast: &s::Ast<'_>, id: s::DeclId, run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let start = self.scope.len();
        for n in Self::qualifier(ast, id) {
            self.scope.push_str(ast[n.kind]);
            self.scope.push_str("::");
        }
        let result = run(self);
        self.scope.truncate(start);
        result
    }

    /// The declarations of a group, or the ranks that it needs. Without `means`
    /// every call has to be on a part of a parameter.
    #[allow(clippy::too_many_arguments)]
    fn elaborate_group(&mut self, ast: &s::Ast<'_>, ids: &[s::DeclId], names: &[String], theorem: bool, ranks: &[usize],
        means: Option<&Means>, scratch: &mut Scratch) -> Result<std::result::Result<Batch, Vec<usize>>>
    {
        let Scratch { arena, ctx, memo, children } = scratch;
        arena.reset();
        ctx.clear();
        memo.clear();
        children.clear();
        let headers: Vec<_> = ids.iter().map(|&id| match &ast[id].kind.item {
            s::Item::Fn(h, ret, body) | s::Item::Theorem(h, ret, body) => (id, h, *ret, *body),
            _ => unreachable!(),
        }).collect();
        arena.levels.bind(ast, &headers.iter().map(|h| h.1).collect::<Vec<_>>())?;

        // First what each of them takes and gives back.
        let id = self.lookup(&Self::arguments_name(&names[0])).ok_or("a parameter has an error")?;
        let family = self.families.get(&id).ok_or("expected a type")?;
        let (first_ctor, rec, universes) = (family.first_ctor(), family.rec, arena.levels.fresh_args(self.arity(id))?);
        let ty = self.db.borrow().decl_type(id).map_err(|_| "invalid type")?;
        let ty = arena.import(self, ty, universes, 0)?;
        let S::Sort(level) = arena.get(ty) else { return Err("expected a type".into()) };
        let arguments = arena.put(S::Global(id, universes))?;
        let mut group = Group { members: vec![], theorem, arguments, first_ctor, rec, universes, level, result: 0, ranks: ranks.to_vec(), by: None, level_calls: RefCell::default() };
        for (ctor, (&(id, h, ret_expr, body), name)) in (first_ctor..).zip(headers.iter().zip(names)) {
            let measure = means.map(|_| measure_for(ast, id).ok_or(NO_MEASURE)).transpose()?;
            let (member, by, result) = self.around(ast, id, |module| {
                ctx.clear();
                let mut el = Elab::new(ast, module, arena, ctx, children);
                let (ret, measure, lends) = el.measured_header(h, theorem, ret_expr, measure)?;
                let result = el.carrier_level(ret, 0)?;
                let (measure, by) = (measure.map(|m| m.0), measure.and_then(|m| m.1));
                let (params, mut ty) = (el.ctx.clone(), ret);
                // The constructor says at which universes the type of the arguments is.
                let taken = el.module.db.borrow().decl_type(ctor).map_err(|_| "invalid constructor")?;
                let (mut taken, mut domains) = (el.a.import(el.module, taken, universes, 0)?, vec![]);
                while let S::Pi(dom, rest) = el.a.get(taken) { domains.push(dom); taken = rest; }
                for (&(_, dom), given) in params.iter().zip(domains).rev() {
                    el.ctx.pop();
                    el.a.attempt(el.module, dom, given, false)?;
                    ty = el.a.put(S::Pi(dom, ty))?;
                }
                Ok((Member { header: h, name: name.clone(), ty, lends, root: id, body, params, ret, measure }, by, result))
            })?;
            if group.members.is_empty() { (group.result, group.by) = (result, by) }
            let same = match (group.by, by) {
                (None, None) => true,
                (Some(a), Some(b)) => arena.attempt(self, a.of, b.of, false).is_ok() && arena.attempt(self, a.less, b.less, false).is_ok(),
                _ => false,
            };
            if !same {
                return Err(err_at(h.name.span, format!("{} call each other, so what gets smaller has to be of one type for all of them", listed(names.iter().map(String::as_str)))))
            }
            arena.levels.unify(group.result, result).map_err(|_| err_at(h.name.span, format!(
                "{} call each other, and what they give back is in different universes. That isn't supported yet", listed(names.iter().map(String::as_str)))))?;
            group.members.push(member);
        }
        if theorem { self.stating(|| arena.levels.generalize())?; }

        // Then the bodies, each with a callback for all of them.
        let ops = operations(self);
        let order = means.map(|m| Ok::<_, Box<Error>>(Smaller { less: match group.by { Some(by) => by.less, None => arena.put(S::Global(m.laws.lt, 0))? }, ops })).transpose()?;
        arena.itself = Some(Itself { names: group.members.iter().map(|m| (ast[m.header.name.kind].to_owned(), m.params.len())).collect(), together: Some(first_ctor) });
        let (mut arms, mut bodies) = (vec![], vec![]);
        for (i, m) in group.members.iter().enumerate() {
            let here = match (order, m.measure) { (Some(order), Some(x)) => Some((order, group.ranked(arena, ops, i, x)?)), _ => None };
            let callback = group.callback(arena, here)?;
            let body = self.around(ast, m.root, |module| {
                ctx.clear();
                ctx.extend(m.params.iter().copied());
                let mut el = Elab::new(ast, module, arena, ctx, children);
                el.locals.extend((0..m.header.params.len()).filter(|&j| m.header.params[j].kind.mode == Mode::Inst));
                el.measured_body(Measured { header: m.header, measure: m.measure, by: group.by, group: Some(&group) }, callback, group.theorem, m.ret, m.body, m.lends.as_ref())
            })?;
            bodies.push(body);
            let arm = arena.put(S::Lam(callback, body))?;
            arms.push(m.abstracted(arena, arm)?);
        }
        let calls = group.level_calls.take();
        if !calls.is_empty() {
            return match group.ranks_for(&calls) {
                Some(ranks) => Ok(Err(ranks)),
                None => {
                    let within = group.members.iter().enumerate().filter(|(i, _)| calls.iter().any(|c| c.0 == *i)).map(|(_, m)| m.name.as_str());
                    Err(err_at(group.members[calls[0].0].header.name.span, format!("{NOT_SMALLER}: {} call each other, and the number stays the same all the way round", listed(within))))
                }
            }
        }

        // One function for all of them.
        let univ_params = arena.levels.generalize()?;
        let w = arena.put(S::Var(0))?;
        let ret = group.result_at(arena, w)?;
        let measure = order.map(|order| Ok::<_, Box<Error>>((order, group.measure_at(arena, ops, w)?))).transpose()?;
        let callback = group.callback(arena, measure)?;
        let body = {
            let out = arena.shift(ret, 1)?;
            let goal = arena.put(S::Pi(callback, out))?;
            let level = arena.levels.max(group.level, group.result)?;
            let (w, rec) = (arena.put(S::Var(1))?, w);
            // The goal has a variable of its own.
            let choice = group.choose(arena, goal, level, &arms, w)?;
            arena.put(S::App(choice, rec))?
        };
        let shared = format!("{}#all", names[0]);
        let first = self.tactics.as_ref().unwrap().env.len() as u32;
        let all = first + u32::from(!theorem);
        let at = ast[group.members[0].body].span;
        // The arms of the shared function, and of the proof of its equation.
        let on_parts = if means.is_some() { None } else {
            let ls = (0..univ_params).map(|i| arena.levels.put(KL::param(i))).collect::<Result<_>>()?;
            let ls = arena.levels.list(ls)?;
            let function = arena.put(S::Global(all, ls))?;
            for x in &mut bodies {
                *x = arena.sub(*x, function)?;
                *x = arena.zonk(*x)?;
            }
            for p in group.members.iter_mut().flat_map(|m| &mut m.params) { p.1 = arena.zonk(p.1)?; }
            ctx.clear();
            let found = Elab::new(ast, self, arena, ctx, children).on_parts(&group, &bodies, function)?.ok_or_else(|| err_at(at, NO_MEASURE))?;
            let run = group.choose(arena, ret, group.result, &found.arms, w)?;
            Some((function, run, found.proofs))
        };
        let mut memo = HashMap::default();
        let mut export = |arena: &mut Arena, x: E| -> Result<KE> {
            let x = arena.zonk(x)?;
            arena.kernel_expr(x, &mut memo, 0)
        };
        let measure = measure.map(|m| export(arena, m.1)).transpose()?;
        let whole = Definition { name: &shared, universes: univ_params, theorem, doms: vec![export(arena, group.arguments)?], ret: export(arena, ret)?,
            callback: export(arena, callback)?, body: export(arena, body)? };
        let declared = match (means, measure, on_parts) {
            (Some(means), Some(measure), _) => {
                let order = group.by.map(|by| by.order(|x| export(arena, x))).transpose()?.unwrap_or_else(|| Order::on_numbers(means));
                whole.declare(self, &order, &measure, at)
            }
            (_, _, Some((function, run, proofs))) => {
                let right = arena.sub(body, function)?;
                let left = arena.put(S::App(function, w))?;
                let holds = arena.put(S::Id(ret, left, right))?;
                let proof = if theorem { None } else {
                    let proof = group.choose(arena, holds, group.result, &proofs, w)?;
                    Some([export(arena, right)?, export(arena, proof)?])
                };
                let run = export(arena, run)?;
                whole.declare_computed(self, run, proof, at)
            }
            _ => Err(NO_MEASURE.into()),
        };
        let mut decls = declared.map_err(|e| {
            // Each member's own part says which of them is wrong.
            let env = &self.tactics.as_ref().unwrap().env;
            let wrong = arms.iter().zip(&group.members).find(|(arm, _)| export(arena, **arm).is_ok_and(|x| env.infer(univ_params, &x, GAS).is_err()));
            match wrong { Some((_, m)) => Box::new(Error { span: ast[m.body].span, ..*e }), None => e }
        })?;
        let mut about = vec![(decls.len() - 1, (!theorem).then(|| format!("{shared}_eq")), at)];

        // Each member is the shared function at its arguments.
        let own_first = first + decls.len() as u32;
        let (mut functions, mut equations) = (vec![], vec![]);
        for (i, m) in group.members.iter().enumerate() {
            let n = m.params.len();
            let mut given = vec![];
            for j in (0..n).rev() { given.push(arena.put(S::Var(j as u32))?); }
            let packed = group.packed(arena, i, &given)?;
            let packed = export(arena, packed)?;
            let doms = m.params.iter().map(|p| export(arena, p.1)).collect::<Result<Vec<_>>>()?;
            let ret = export(arena, m.ret)?;
            let def = |ty: KE, body: KE| k::Decl::Def { univ_params, ty: kbind(&doms, ty, false), body: kbind(&doms, body, true), reducible: !theorem };
            functions.push(def(ret.clone(), own(all, univ_params).app(packed.clone())));
            if theorem { continue }
            let k::Decl::Def { ty: equation, .. } = &decls[3] else { unreachable!() };
            let Pi(_, equation) = &**equation else { return Err("expected an equation".into()) };
            let Id(_, _, right) = &**equation else { return Err("expected an equation".into()) };
            let unpack = Unpack { all, first: own_first, first_ctor, universes: univ_params, members: names.len() };
            let right = unpack.right_side(right, i, &packed)?;
            let left = own(own_first + i as u32, univ_params).apps((0..n).rev().map(kv));
            let k::Decl::Def { ty, body, .. } = def(Id(ret, left, right).expr(), own(all + 2, univ_params).app(packed)) else { unreachable!() };
            equations.push(k::Decl::Def { univ_params, ty, body, reducible: false });
        }
        let env = &mut self.tactics.as_mut().unwrap().env;
        for (decl, m) in functions.iter().zip(&group.members).chain(equations.iter().zip(&group.members)) {
            let k::Decl::Def { univ_params, ty, reducible, .. } = decl else { unreachable!() };
            let view = if *reducible { decl.clone() } else { k::Decl::Axiom { univ_params: *univ_params, ty: ty.clone() } };
            let name = if *reducible { m.name.clone() } else { format!("{}_eq", m.name) };
            match env.add(&view, if *reducible { GAS } else { crate::VIEW_GAS }) {
                Ok(_) => {}
                Err(k::Error::Fuel | k::Error::Depth) if !*reducible => env.assume(env.len() as u32, view)
                    .map_err(|e| Error { message: format!("K1 rejected `{name}`: {e:?}"), ..*Box::<Error>::from("") })
                    .map_err(|e| Box::new(e).at(ast[m.body].span))?,
                Err(e) => return Err(Box::new(Error { message: format!("K1 rejected `{name}`: {e:?}"), ..*Box::<Error>::from("") }).at(ast[m.body].span)),
            }
            about.push((decls.len() + about.len() - 1, Some(name), ast[m.body].span));
        }
        decls.extend(functions);
        decls.extend(equations);
        Ok(Ok(Batch { decls, first, universes: univ_params, loops: vec![], about }))
    }
}
