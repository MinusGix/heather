//! Whole functions: how they are called, their proof, and calls of others.
use super::*;

/// A function type, taken apart: its parameters, each over the ones before,
/// the result over all of them, and how the function is called.
pub(super) struct Shape { pub params: Vec<Local>, pub uses: Vec<Vec<Ty>>, pub result: Local, pub ways: Vec<Vec<Ty>>, pub us: Vec<Ty>, pub choice: bool }

/// The fields of a `NativeCode`.
pub(super) struct Made { pub name: Local, routine: Local, how: Local, pub code: Local, pub needs: Local, pub right: Local }

/// A function that calls itself. It is read from its equation
/// `f(xs) == step(xs, callback)`, where `callback` takes arguments and the
/// proof that they are smaller, and gives `f` of them. The context has `k`, what holds of all calls
/// with a measure below `k`, and after the parameters that theirs is below `k + 1`.
#[derive(Clone)]
pub(super) struct Recursion { pub f: Local, ty: Local, pub count: usize, pub callback: Fun, routine: Local, measure: Fun }

/// The step of such a function, with its type, the equation, and what the
/// equation leaves out of the step. In all of them the types of a generic one come before the arguments.
#[derive(Clone, Copy)]
struct Unfolding { f: Local, step: u32, same: u32, agrees: u32, ty: Local, says: Local }

/// `step(xs, callback)` for some arguments, and what is in it.
struct Unfolded { right: Local, callback: Local, measure: Local, less: Local }

/// How many entries of the context come before the parameters.
const ALONE: usize = 2;
const AGAIN: usize = 4;
/// Where `k` and what holds below it are.
const BOUND: usize = 2;
const SMALLER: usize = 3;

impl Reader<'_, '_, '_> {
    /// Whether a function is made of a step, since it calls itself.
    pub(super) fn has_step(&self, id: u32) -> bool { self.steps_of(id).is_some() }

    /// What `decreases` made for a function: its step, the equation, and what that leaves out.
    fn steps_of(&self, id: u32) -> Option<[u32; 3]> {
        let module = &self.t.el.module;
        let name = module.global_name(id);
        let find = |end: &str| match module.origin(id) {
            Some(home) => module.lookup(&format!("{home}::{name}{end}")).or_else(|| module.lookup(&format!("{name}{end}"))).filter(|&i| module.origin(i) == Some(home)),
            None => module.lookup(&format!("{name}{end}")),
        };
        Some([find("#step")?, find("_eq")?, find("#agrees")?])
    }

    /// The same with their types. `f` is a function, or a generic one with its types.
    fn unfolding(&mut self, f: Local) -> Result<Option<Unfolding>> {
        let N::Global(id, _) = self.t.el.a.head_of(f) else { return Ok(None) };
        let Some([step, same, agrees]) = self.steps_of(id) else { return Ok(None) };
        let [f, ty, says] = [self.t.global_id(id)?, self.type_of(step)?, self.type_of(same)?];
        Ok(Some(Unfolding { f, step, same, agrees, ty, says }))
    }

    pub(super) fn type_of(&mut self, id: u32) -> Result<Local> {
        let ls = self.t.el.a.levels.list(vec![0; self.t.el.module.arity(id).into()])?;
        let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "`read`: a declaration without a type")?;
        let ty = self.t.el.a.import(self.t.el.module, ty, ls, 0)?;
        self.t.copy(ty)
    }

    /// Whether `x` is a text that has a length and bytes, but no place in the memory, or a struct with such a field.
    pub(super) fn placeless(&mut self, x: Local, ty: Local, line: &mut Line) -> Result<bool> {
        let x = self.t.without_name(x)?;
        if let Some(kind) = self.machine(ty)? {
            if !matches!(kind, Ty::Buffer(_)) { return Ok(false) }
            let list = self.t.whnf(ty)?;
            let item = self.t.el.a.head_args(list).1[0];
            if !self.has_length(item, x)? { return Ok(false) }
            let before = self.before(line);
            return match self.value(&self.t.exp(x), ty, line) {
                Ok(_) => Ok(false),
                Err(e) if !e.resource => { self.take_back(before, line); Ok(true) }
                Err(e) => Err(e),
            }
        }
        // The fields are only looked at if they are written there.
        let N::Global(c, _) = self.t.el.a.head_args(x).0 else { return Ok(false) };
        let Some(family) = self.t.el.module.built_by(c) else { return Ok(false) };
        let args = self.t.el.a.head_args(x).1;
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        for (i, (_, ty)) in self.fields(ty, x)?.unwrap_or_default().into_iter().enumerate() {
            if let Some(&y) = args.get(params + i) && self.placeless(y, ty, line)? { return Ok(true) }
        }
        Ok(false)
    }

    /// Whether this is so of an argument of a call.
    pub(super) fn lacks_place(&mut self, id: u32, e: &Exp, line: &mut Line) -> Result<bool> {
        let mut ty = self.type_of(id)?;
        for x in e.args.iter().rev() {
            let N::Pi(a, b) = self.t.whnf(ty).map(|ty| self.t.el.a.get(ty))? else { break };
            let y = self.t.term(x)?;
            if self.placeless(y, a, line)? { return Ok(true) }
            ty = self.t.sub(b, y)?;
        }
        Ok(false)
    }

    /// Refuse a function that is only for proofs.
    pub(super) fn not_spec(&mut self, id: u32) -> Result<()> {
        if !self.t.el.module.registrations.spec.contains(&id) { return Ok(()) }
        let f = self.t.global_id(id)?;
        self.refuse(f, "it is a `spec fn`, which is only for proofs")
    }

    /// Take a function type apart. Enters its parameters.
    pub(super) fn shape(&mut self, ty: Local) -> Result<Shape> {
        let (mut params, mut uses, mut rest) = (vec![], vec![], self.t.whnf(ty)?);
        while let N::Pi(a, b) = self.t.el.a.get(rest) {
            uses.push(self.parts_types(a)?);
            params.push(a);
            self.t.ctx.push(a);
            rest = self.t.whnf(b)?;
        }
        let (ways, choice) = match self.choice(rest)? {
            Some((_, ctors)) => (ctors.into_iter().map(|c| c.2).collect(), true),
            None => (vec![self.parts_types(rest)?], false),
        };
        let us = uses.concat();
        Ok(Shape { params, uses, result: rest, ways, us, choice })
    }

    /// Refuse a function with a result that the code would leave out, or with lanes on
    /// either side, which have no place in a call.
    fn nothing_lost(&mut self, shape: &Shape) -> Result<()> {
        let count = shape.params.len();
        let types = shape.params.iter().enumerate().map(|(i, &ty)| (ty, count - i, &shape.uses[i])).chain(shape.ways.iter().map(|way| (shape.result, 0, way)));
        for (ty, by, places) in types {
            if places.iter().any(|t| t.has_lanes()) {
                let ty = self.t.shift(ty, by)?;
                return self.refuse(ty, "a function that is called can't take or give lanes yet. One that is only used by others needs no code of its own: it becomes a part of theirs")
            }
        }
        match self.choice(shape.result)? {
            None => if let Some(ty) = self.lost(shape.result)? { return self.not_given(ty) },
            Some((_, ctors)) => for (_, domains, _) in ctors {
                let level = self.t.level();
                for a in domains {
                    if let Some(ty) = self.lost(a)? { return self.not_given(ty) }
                    self.t.ctx.push(a);
                }
                self.t.ctx.truncate(level);
            },
        }
        Ok(())
    }

    fn not_given<T>(&mut self, ty: Local) -> Result<T> {
        let why = if self.places(ty)?.is_some() { "the function gives a block of these back, and so far each place of a block holds a word, as in `Slots<u64, n>`. For a struct, take a block for each field" }
            else { "the function gives something of this type back, and no register or buffer holds it. If it is a proof, wrap it in `Squash`" };
        self.refuse(ty, why)
    }

    /// How a result leaves a function, and with which label for each constructor.
    fn results(&mut self, shape: &Shape) -> Result<Dest> {
        if !shape.choice {
            let (_, put) = self.put_all(shape.result)?;
            let last = self.at_last(shape.result, &Default::default())?;
            return Ok(Dest { last, ..self.dest(shape.ways.clone(), To::Label(0), shape.result, put)? })
        }
        let (ty, ctors) = self.choice(shape.result)?.unwrap();
        let ways = self.t.ways(shape.ways.iter())?;
        let left = self.t.left(ways)?;
        let out = self.by_choice(ty, left, &ctors, |me, k, fields| {
            let xs = me.handed(&ctors[k].1, fields, fields.len())?;
            let xs = me.t.tuple(&ctors[k].2, &xs)?;
            me.leaving(&shape.ways, k, xs)
        })?;
        let last = self.at_last(ty, &Default::default())?;
        Ok(Dest { last, ..self.dest_of(shape.ways.clone(), To::Each((0..ctors.len()).collect::<Vec<_>>().into()), out)? })
    }

    /// Native code for `f`, as a term of type `Native(f)`.
    pub(super) fn native(&mut self, a: Local, f: Local) -> Result<Local> {
        let (N::Global(id, _), given) = self.t.el.a.head_args(f) else { return self.refuse(f, "it has no name. Define the function first") };
        if given.iter().any(|&x| !self.t.el.a.is_closed(x)) { return self.refuse(f, "it is given something that isn't known here") }
        self.not_spec(id)?;
        if let Some(all) = self.natives.get_mut(&id) { all.retain(|x| x.0 != given); }
        let types = given.iter().map(|&x| self.in_full(x)).collect::<Result<Vec<_>>>()?.join(", ");
        let name = self.named(id, &if given.is_empty() { String::new() } else { format!("<{types}>") })?;
        let Made { routine, how, code, needs, right, .. } = self.function(a, f, name)?;
        self.t.call(if self.t.asks { "AskingCode::mk" } else { "NativeCode::mk" }, &[a, f, routine, how, code, needs, right])
    }

    /// The code of the closed function `f`, whose routine gets this name.
    pub(super) fn function(&mut self, a: Local, f: Local, name: Local) -> Result<Made> {
        // `NativeCode` is about functions between values.
        if self.t.el.carrier_level(a, 0)? != 0 {
            let f = self.t.show(f);
            return Err(err(format!("`read` can't make code for `{f}`: it takes or gives types, and there are none at run time. If it works for any type, say which one you want, as in `Native(twice<Output>)`")))
        }
        // The context of all that follows: a program, what the calls need of
        // it, for a recursion what holds of smaller calls, and the parameters.
        let program = self.t.global("Program")?;
        self.t.ctx.push(program);
        let needs = self.needs()?;
        self.t.ctx.push(needs);
        let equation = self.unfolding(f)?;
        let mut smaller = None;
        if let Some(of) = equation {
            self.t.ctx.push(Local::NAT);
            let below = self.smaller(a, f, name, of)?;
            smaller = Some(below);
            self.t.ctx.push(below);
        }
        let shape = self.shape(a)?;
        let mut scope = self.t.empty_scope()?;
        let count = shape.params.len();
        self.t.parameters = (self.t.level() - count, count);
        if let (N::Global(id, _), _) = self.t.el.a.head_args(f) {
            self.root = Some(id);
            let ast = self.t.el.ast;
            self.t.names = match self.t.el.module.written_as(ast, id) {
                Some((root, _)) if let crate::Item::Fn(h, ..) = &ast[root].kind.item => h.params.iter().map(|p| ast[p.kind.name.kind].to_owned()).collect(),
                _ => vec![],
            };
        }
        let mut e = self.t.exp(f);
        for i in 0..count { let x = self.t.var(count - 1 - i)?; e.args.push(self.t.src(x)); }
        let whole = self.t.whole(&e)?;
        let mut values = vec![];
        for (i, &param) in shape.params.iter().enumerate() {
            let x = self.t.var(count - 1 - i)?;
            let ty = self.t.shift(param, count - i)?;
            let mut at = vec![];
            for (x, t) in self.parts(ty, x)? {
                at.push((scope.size, t));
                scope = self.grow(&scope, t, x)?;
                values.push(x);
            }
            if !at.is_empty() { self.hold(x, ty, &at)?; }
            self.has_facts(x, ty, &mut scope)?;
        }
        self.nothing_lost(&shape)?;
        self.loud = self.t.asks && shape.us.iter().chain(shape.ways.iter().flatten()).any(|t| matches!(t, Ty::Thing(_)));
        if self.loud && equation.is_some() {
            return self.refuse(f, "it calls itself, it is lent something from outside, such as an output, and it may ask for more memory than there can be. There is no code for all three. With a loop there is")
        }
        let dest = self.results(&shape)?;
        let routine = self.routine(name, &shape, &dest)?;
        let read = match equation {
            None => self.tail(e, shape.result, scope, &dest)?,
            Some(of) => {
                let Unfolded { right, callback, measure, less } = self.unfolded(f, of, count)?;
                self.recursion = Some(Recursion { f, ty: a, count, callback: self.t.name(callback)?, routine, measure: self.t.name(measure)? });
                let bound = self.entry(BOUND)?;
                let bound = self.t.put(N::Succ(bound))?;
                let below = self.t.apply(less, &[measure, bound])?;
                self.t.ctx.push(below);
                let (x, y, ty) = (self.t.shift(whole, 1)?, self.t.shift(right, 1)?, self.t.shift(shape.result, 1)?);
                let (_, xs) = self.t.el.a.head_args(x);
                let same = self.t.global_id(of.same)?;
                let same = self.t.apply(same, &xs)?;
                let callback = self.t.shift(callback, 1)?;
                let same = self.step_is(of, callback, same, [ty, x, y], &xs)?;
                let e = self.t.exp(y);
                let rest = self.tail(e, ty, scope.clone(), &dest)?;
                let y = self.t.at(rest.value)?;
                let proof = self.same_value(&rest, &scope, &dest, [ty, x, y, same])?;
                self.done_or(rest.stops, rest.code, proof, x, &dest)?
            }
        };

        // For one that prints: what it claims if it stops, and that this is what it promises.
        self.promise = if self.loud && read.stops {
            let x = self.t.at(read.value)?;
            let (claim, promised) = (self.claim(&dest, x)?, self.promised(&shape, &dest, x)?);
            Some((self.t.name(claim)?, self.t.name(promised)?))
        } else { None };

        if self.recursion.is_some() && shape.us.iter().any(|t| t.is_block()) {
            let own = self.own_uses.clone();
            self.own_uses = Rc::new(self.used_in(read.code, shape.us.len(), &own)?);
        }

        // Its proof, for the arguments in the context.
        let us = self.t.tys(&shape.us)?;
        let ty = self.t.global("Ty")?;
        let start = self.t.call("Table::of_list", &[ty, us])?;
        let code_ty = self.t.el.module.built_by(self.t.id("Code::jump")).unwrap();
        let code_ty = self.t.global_id(code_ty)?;
        let code_ty = self.t.apply(code_ty, &[dest.ways, start])?;
        let found = self.found(routine, code_ty, read.code, 0)?;
        // λ p found needs …
        self.t.ctx = vec![program, found];
        let shifted = self.over(needs, &[0])?;
        self.t.ctx.push(shifted);
        let mut every = None;
        if let Some(smaller) = smaller {
            every = Some(self.every(smaller, &shape, routine, &values, &read)?);
        }
        // … x1 s1 …
        let mut vars = vec![0, 2];
        // No parameter or result mentions what a recursion has in between.
        if every.is_some() { vars.extend([0; AGAIN - ALONE]); }
        let mut smalls = vec![];
        for i in 0..count {
            let ty = self.over(shape.params[i], &vars)?;
            vars.push(self.t.level());
            self.t.ctx.push(ty);
            if shape.uses[i].is_empty() { continue }
            let (ty, x) = (self.t.shift(ty, 1)?, self.t.var(0)?);
            let parts = self.parts(ty, x)?;
            let xs: Vec<_> = parts.iter().map(|p| p.0).collect();
            let small = self.small_all(&shape.uses[i], &xs)?;
            smalls.push((self.t.level(), shape.uses[i].len()));
            self.t.ctx.push(small);
        }
        let given = values.iter().map(|&x| self.over(x, &vars)).collect::<Result<Vec<_>>>()?;
        let mut fits = vec![];
        for (at, n) in smalls {
            let s = self.t.var(self.t.level() - 1 - at)?;
            fits.extend((0..n).map(|i| (s, i, n)));
        }
        let small = self.fits(&shape.us, &given, &fits)?;
        let mut right = match every {
            None => self.right(&shape, routine, &read, &given, small, &vars)?,
            Some(every) => {
                let args = vars[AGAIN..].iter().map(|&j| self.entry(j)).collect::<Result<Vec<_>>>()?;
                let m = self.unfolded_at(f, equation.unwrap(), &args)?.measure;
                let (every, next) = (self.t.at(every)?, self.t.put(N::Succ(m))?);
                let x = self.t.apply(every, &[next])?;
                let below = self.t.call("below_next", &[m])?;
                let x = self.t.apply(x, &args)?;
                self.t.apply(x, &[below, small])?
            }
        };
        while self.t.level() > 0 { right = self.t.leave(right)?; }
        let needs = self.t.lam(program, needs)?;
        let how = self.passing(a, &shape, &dest)?;
        Ok(Made { name, routine, how, code: read.code, needs, right })
    }

    /// The name of a routine for a function. It only has to differ from those of others.
    pub(super) fn named(&mut self, id: u32, what: &str) -> Result<Local> {
        let module = &self.t.el.module;
        let name = format!("{}::{}{what}", module.origin(id).unwrap_or_default(), module.global_name(id));
        let digest = crate::sha::digest(name.as_bytes());
        self.t.put(N::Lit(u64::from_be_bytes(digest[..8].try_into().unwrap())))
    }

    /// A closed term with the full names of all that it mentions. Two different ones are written in two ways.
    fn in_full(&mut self, x: Local) -> Result<String> {
        let (head, args) = self.t.el.a.head_args(x);
        let mut out = match head {
            N::Global(id, _) => format!("{}::{}", self.t.el.module.origin(id).unwrap_or_default(), self.t.el.module.global_name(id)),
            // Numbers, functions and the like: as they are printed, with the place in the arena left out.
            _ => return Ok(self.t.show(x)),
        };
        if !args.is_empty() { out += &format!("<{}>", args.iter().map(|&a| self.in_full(a)).collect::<Result<Vec<_>>>()?.join(", ")); }
        Ok(out)
    }

    fn routine(&mut self, name: Local, shape: &Shape, dest: &Dest) -> Result<Local> {
        let us = self.t.tys(&shape.us)?;
        self.t.call("Routine::mk", &[name, us, dest.ways])
    }

    /// `v`, in a context in which entry `i` of its own is entry `vars[i]`.
    fn along(&mut self, v: Fun, vars: &[usize]) -> Result<Local> {
        let mut x = v.f;
        for &j in &vars[..v.level] { let y = self.t.var(self.t.level() - 1 - j)?; x = self.t.apply(x, &[y])?; }
        Ok(x)
    }

    /// Entry `i` of the context.
    fn entry(&mut self, i: usize) -> Result<Local> { self.t.var(self.t.level() - 1 - i) }

    /// `Returns(p)(routine, given, left)`, in a context `[p, found, …]`.
    fn right(&mut self, shape: &Shape, routine: Local, read: &Read, given: &[Local], small: Local, vars: &[usize]) -> Result<Local> {
        let (p, found) = (self.program()?, self.entry(1)?);
        let (v, x, h) = (self.t.tuple(&shape.us, given)?, self.along(read.left, vars)?, self.along(read.proof, vars)?);
        let of = [p, routine, read.code, found, v, x, small];
        if !read.stops {
            let right = self.t.call("native_right", &[&of[..], &[h]].concat())?;
            return if self.t.asks { self.t.call("always_arrives", &[p, routine, v, x, right]) } else { Ok(right) }
        }
        if let Some((claim, promised)) = self.promise {
            let (claim, promised) = (self.along(claim, vars)?, self.along(promised, vars)?);
            return self.t.call("asking_right", &[&of[..], &[claim, h, promised]].concat())
        }
        // None of its ways out has a thing in it.
        let none = self.small_data()?;
        self.t.call("quiet_right", &[&of[..], &[h, none]].concat())
    }

    // Recursion.

    /// The step for the last `count` entries of the context.
    fn unfolded(&mut self, f: Local, of: Unfolding, count: usize) -> Result<Unfolded> {
        let xs = (0..count).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
        self.unfolded_at(f, of, &xs)
    }

    fn unfolded_at(&mut self, f: Local, of: Unfolding, xs: &[Local]) -> Result<Unfolded> {
        let xs = &[&self.t.el.a.head_args(f).1, xs].concat()[..];
        // The last parameter of a step is the callback:
        // `(ys) → less(measure(ys), measure(xs)) → …`.
        let odd = || err("`read`: the step of this function doesn't have the parameters of the function and a callback");
        let mut ty = of.ty;
        for _ in xs { let N::Pi(_, b) = self.t.el.a.get(ty) else { return Err(odd()) }; ty = b; }
        let N::Pi(callback, _) = self.t.el.a.get(ty) else { return Err(odd()) };
        let mut rest = self.over_terms(callback, xs)?;
        let mut ys = vec![];
        for _ in 0..=xs.len() { let N::Pi(a, b) = self.t.el.a.get(rest) else { return Err(odd()) }; ys.push(a); rest = b; }
        let (less, args) = self.t.el.a.head_args(ys[xs.len()]);
        let less = self.t.put(less)?;
        let [_, measure] = args[..] else { return Err(odd()) };
        // It doesn't mention `ys`, so what they are doesn't matter.
        let measure = self.over_terms(measure, &vec![of.f; xs.len()])?;
        let mut again = of.f;
        for i in 0..xs.len() { let y = self.t.var(xs.len() - i)?; again = self.t.apply(again, &[y])?; }
        for ty in ys.into_iter().rev() { again = self.t.lam(ty, again)?; }
        let step = self.t.global_id(of.step)?;
        let right = self.t.apply(step, xs)?;
        Ok(Unfolded { right: self.t.apply(right, &[again])?, callback: again, measure, less })
    }

    /// `x == right`, where `x` is the function for `xs` and `right` its step.
    /// The equation says what the step gives without what only proofs used.
    fn step_is(&mut self, of: Unfolding, callback: Local, same: Local, [ty, x, right]: [Local; 3], xs: &[Local]) -> Result<Local> {
        // Every call of the callback is the function: `λ ys less => Refl`.
        let N::Global(id, _) = self.t.el.a.get(of.f) else { unreachable!() };
        let (mut doms, mut call, mut out) = (vec![], callback, self.type_of(id)?);
        while let N::Lam(dom, b) = self.t.el.a.get(call) { doms.push(dom); call = b; }
        for _ in xs { out = self.t.whnf(out)?; let N::Pi(_, b) = self.t.el.a.get(out) else { unreachable!() }; out = b; }
        let out = self.t.shift(out, 1)?;
        let mut each = self.t.put(N::Refl(out, call))?;
        for a in doms.into_iter().rev() { each = self.t.lam(a, each)?; }
        let mut says = of.says;
        while let N::Pi(_, b) = self.t.el.a.get(says) { says = b; }
        let N::Id(_, _, simple) = self.t.el.a.get(says) else { unreachable!() };
        let simple = self.t.copy(simple)?;
        let simple = self.over_terms(simple, xs)?;
        let agrees = self.t.global_id(of.agrees)?;
        let agrees = self.t.apply(agrees, xs)?;
        let agrees = self.t.apply(agrees, &[callback, each])?;
        self.t.call("step_same", &[ty, x, right, simple, same, agrees])
    }

    /// In `[p, needs, k]`: the routine returns what the function gives whenever
    /// the measure of the arguments is below `k`.
    fn smaller(&mut self, a: Local, f: Local, name: Local, of: Unfolding) -> Result<Local> {
        let shape = self.shape(a)?;
        let count = shape.params.len();
        let dest = self.results(&shape)?;
        let routine = self.routine(name, &shape, &dest)?;
        let (mut whole, mut values) = (f, vec![]);
        for (i, &param) in shape.params.iter().enumerate() {
            let x = self.t.var(count - 1 - i)?;
            let ty = self.t.shift(param, count - i)?;
            values.extend(self.parts(ty, x)?.into_iter().map(|p| p.0));
            whole = self.t.apply(whole, &[x])?;
        }
        let Unfolded { measure, less, .. } = self.unfolded(f, of, count)?;
        let bound = self.entry(BOUND)?;
        let below = self.t.apply(less, &[measure, bound])?;
        let small = self.small_all(&shape.us, &values)?;
        let (p, v, x) = (self.program()?, self.t.tuple(&shape.us, &values)?, self.out(&dest, whole)?);
        let returns = self.t.call(if self.t.asks { "Arrives" } else { "Returns" }, &[p, routine, v, x])?;
        let mut out = self.t.shift(returns, 2)?;
        let small = self.t.shift(small, 1)?;
        out = self.t.put(N::Pi(small, out))?;
        out = self.t.put(N::Pi(below, out))?;
        for _ in 0..count { let ty = self.t.ctx.pop().unwrap(); out = self.t.put(N::Pi(ty, out))?; }
        Ok(out)
    }

    /// In `[p, found, needs]`: a function of `k` that proves `smaller`, by
    /// induction on `k`.
    fn every(&mut self, smaller: Local, shape: &Shape, routine: Local, values: &[Local], read: &Read) -> Result<Fun> {
        let (p, needs, count) = (0, 2, shape.params.len());
        let level = self.t.level();
        self.t.ctx.push(Local::NAT);
        let body = self.over(smaller, &[p, needs, level])?;
        let motive = self.t.leave(body)?;
        let of = |me: &mut Self, k: Local| -> Result<Local> {
            let motive = me.t.shift(motive, me.t.level() - level)?;
            let x = me.t.apply(motive, &[k])?;
            let x = me.t.el.a.beta(x)?;
            me.t.copy(x)
        };
        // The parameters, and that their measure is below the bound.
        let enter = |me: &mut Self, mut ty: Local| -> Result<Local> {
            for _ in 0..=count { let N::Pi(a, b) = me.t.el.a.get(ty) else { unreachable!() }; me.t.ctx.push(a); ty = b; }
            Ok(ty)
        };
        let none = self.t.put(N::Zero)?;
        let none = of(self, none)?;
        let rest = enter(self, none)?;
        let (_, args) = { let below = *self.t.ctx.last().unwrap(); self.t.el.a.head_args(below) };
        let (m, h) = (self.t.shift(args[0], 1)?, self.t.var(0)?);
        let never = self.t.call("smaller_below", &[m, h])?;
        let mut zero = self.t.absurd(rest, never)?;
        while self.t.level() > level { zero = self.t.leave(zero)?; }

        self.t.ctx.push(Local::NAT);
        let k = self.t.var(0)?;
        let before = of(self, k)?;
        self.t.ctx.push(before);
        let k = self.t.var(1)?;
        let next = self.t.put(N::Succ(k))?;
        let after = of(self, next)?;
        let rest = enter(self, after)?;
        let N::Pi(small, _) = self.t.el.a.get(rest) else { unreachable!() };
        self.t.ctx.push(small);
        let s = self.t.var(0)?;
        let vars: Vec<_> = [p, needs].into_iter().chain(level..=level + 2 + count).collect();
        let given = values.iter().map(|&x| self.over_from(x, AGAIN + count, &vars)).collect::<Result<Vec<_>>>()?;
        let mut next = self.right(shape, routine, read, &given, s, &vars)?;
        while self.t.level() > level { next = self.t.leave(next)?; }

        self.t.ctx.push(Local::NAT);
        let (motive, zero, next, n) = (self.t.shift(motive, 1)?, self.t.shift(zero, 1)?, self.t.shift(next, 1)?, self.t.var(0)?);
        let every = self.t.put(N::ElimNat(motive, zero, next, n))?;
        let every = self.t.leave(every)?;
        self.t.name(every)
    }

    /// `x`, over a context in which entry `i` of the present one is entry `vars[i]`.
    fn over(&mut self, x: Local, vars: &[usize]) -> Result<Local> { self.over_from(x, vars.len(), vars) }

    fn over_from(&mut self, x: Local, level: usize, vars: &[usize]) -> Result<Local> {
        let mut env = Src { x, env: None, level: self.t.level(), of: None };
        for &j in &vars[..level] { let y = self.t.var(self.t.level() - 1 - j)?; env = self.t.bind(&env, x, y); }
        self.t.term(&env)
    }

    /// `p(routine) == Some(code)`, under `by` binders after the program.
    fn found(&mut self, routine: Local, code_ty: Local, code: Local, by: usize) -> Result<Local> {
        let p = self.t.var(by)?;
        let (option, some) = (self.t.known("Option")?, self.t.known("Some")?);
        let (option, some) = (self.t.global_id(option)?, self.t.global_id(some)?);
        let (ty, x) = (self.t.apply(option, &[code_ty])?, self.t.apply(some, &[code_ty, code])?);
        let got = self.t.apply(p, &[routine])?;
        self.t.put(N::Id(ty, got, x))
    }

    pub(super) fn small(&mut self, u: Ty, x: Local) -> Result<Local> { let u = self.t.ty(u)?; self.t.call("small", &[u, x]) }

    pub(super) fn small_all(&mut self, us: &[Ty], xs: &[Local]) -> Result<Local> {
        let (list, values) = (self.t.tys(us)?, self.t.tuple(us, xs)?);
        self.t.call("small_all", &[list, values])
    }

    /// The proof of `small_all(us)(xs)`, from where that of each part is.
    pub(super) fn fits(&mut self, us: &[Ty], xs: &[Local], parts: &[(Local, usize, usize)]) -> Result<Local> {
        let mut out = self.t.put(N::Triv(0))?;
        for i in (0..us.len()).rev() {
            // Part `k` of `n` in the proof `s` of an argument.
            let (mut s, k, _) = parts[i];
            let first = i - k;
            for j in first..=i {
                let (a, b) = (self.small(us[j], xs[j])?, self.small_all(&us[j + 1..first + parts[i].2], &xs[j + 1..first + parts[i].2])?);
                s = self.t.call(if j == i { "Pair::fst" } else { "Pair::snd" }, &[a, b, s])?;
            }
            let (a, b) = (self.small(us[i], xs[i])?, self.small_all(&us[i + 1..], &xs[i + 1..])?);
            out = self.t.call("Pair::mk", &[a, b, s, out])?;
        }
        Ok(out)
    }

    // How a function is called.

    fn passing(&mut self, a: Local, shape: &Shape, dest: &Dest) -> Result<Local> {
        self.t.ctx.clear();
        // The same closed type, one parameter after another.
        let mut rest = self.t.whnf(a)?;
        let mut types = vec![];
        for _ in &shape.params {
            let N::Pi(a, b) = self.t.el.a.get(rest) else { unreachable!() };
            types.push((a, b));
            self.t.ctx.push(a);
            rest = self.t.whnf(b)?;
        }
        let level = shape.params.len();
        let out = {
            // `dest.out` is over what comes before the parameters as well.
            let before = if self.recursion.is_some() { AGAIN } else { ALONE };
            let mut x = dest.out.f;
            for i in 0..dest.out.level {
                let y = if i < before { Local::NAT } else { self.t.var(level + before - 1 - i)? };
                x = self.t.apply(x, &[y])?;
            }
            let x = self.t.el.a.beta(x)?;
            self.t.copy(x)?
        };
        let mut how = self.t.call("Passing::gives", &[rest, dest.ways, out])?;
        for (i, (a, b)) in types.into_iter().enumerate().rev() {
            how = self.t.leave(how)?;
            let family = self.t.lam(a, b)?;
            let later = self.t.tys(&shape.uses[i + 1..].concat())?;
            how = if shape.uses[i].is_empty() {
                self.t.call("Passing::knows", &[a, family, later, dest.ways, how])?
            } else {
                let (us, put) = self.put_all(a)?;
                let us = self.t.tys(&us)?;
                self.t.call("Passing::takes", &[a, us, put, family, later, dest.ways, how])?
            };
        }
        Ok(how)
    }

    // Calls.

    /// What a program has to have for the functions that are called.
    fn needs(&mut self) -> Result<Local> {
        let mut out = self.t.put(N::Unit(0))?;
        for id in self.called.clone().into_iter().rev() {
            let one = self.need(id, 0)?;
            out = self.t.call("Pair", &[one, out])?;
        }
        Ok(out)
    }

    /// The function that a native declaration is for, and its type.
    fn native_of(&mut self, id: u32) -> Result<(Local, Local, Local)> {
        let (n, ty) = {
            let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "invalid native")?;
            (self.t.global_id(id)?, self.t.el.a.import(self.t.el.module, ty, 0, 0)?)
        };
        let ty = self.t.copy(ty)?;
        let ty = self.t.whnf(ty)?;
        let (_, args) = self.t.el.a.head_args(ty);
        Ok((n, args[0], args[1]))
    }

    fn part(&mut self, id: u32, k: u32) -> Result<Local> {
        let (n, a, f) = self.native_of(id)?;
        // Both have the same fields.
        let proj = self.t.global_id(self.t.id(if self.askers.contains(&id) { "AskingCode" } else { "NativeCode" }) + 2 + k)?;
        self.t.apply(proj, &[a, f, n])
    }

    /// Whether a function that asks for memory is called here. If not, it is read as a part of this one. That is so if it is
    /// lent something from outside, since then it is a part of what is printed.
    pub(super) fn can_ask(&mut self, id: u32) -> Result<bool> {
        if !self.t.asks { return Ok(false) }
        let a = self.native_of(id)?.1;
        let ctx = std::mem::take(&mut self.t.ctx);
        let shape = self.shape(a)?;
        self.t.ctx = ctx;
        Ok(!shape.us.iter().chain(shape.ways.iter().flatten()).any(|t| matches!(t, Ty::Thing(_))))
    }

    /// That the program, `by` entries out, has a native function.
    fn need(&mut self, id: u32, by: usize) -> Result<Local> {
        let (n, a, f) = self.native_of(id)?;
        let p = self.t.var(by)?;
        self.t.call(if self.askers.contains(&id) { "LinkedAsking" } else { "LinkedCode" }, &[a, f, n, p])
    }

    /// Which of its inputs a function that is called changes or hands on, by their number. Its code says it.
    fn uses_up(&mut self, by: &Callee, shape: &Shape) -> Result<Rc<Vec<usize>>> {
        if !shape.us.iter().any(|t| t.is_block()) { return Ok(Rc::default()) }
        let Callee::Native(id) = *by else { return Ok(self.own_uses.clone()) };
        if let Some(uses) = self.uses.get(&id) { return Ok(uses.clone()) }
        let code = self.part(id, 2)?;
        let mut uses: Rc<Vec<usize>> = Rc::default();
        loop {
            let more = self.used_in(code, shape.us.len(), &uses)?;
            if more == *uses { break }
            uses = Rc::new(more);
        }
        self.uses.insert(id, uses.clone());
        Ok(uses)
    }

    /// Those of the first `count` places that this code uses up on one of its ways, if a call of
    /// itself uses up `own`.
    fn used_in(&mut self, code: Local, count: usize, own: &[usize]) -> Result<Vec<usize>> {
        let mut out = own.to_vec();
        let mut todo = vec![code];
        while let Some(code) = todo.pop() {
            let code = self.t.whnf(code)?;
            let (N::Global(id, _), args) = self.t.el.a.head_args(code) else { return Err(err("`read`: the code of a function that is called isn't written out")) };
            let is = |name| id == self.t.id(name);
            let gone = if is("Code::jump") { self.blocks_in(args[4])? }
            else if is("Code::set") {
                todo.push(args[4]);
                let op = self.t.whnf(args[2])?;
                let op = match self.t.el.a.head_args(op) { (N::Global(id, _), of) if id == self.t.id("Op::owning") => self.t.whnf(of[0])?, _ => continue };
                if !matches!(self.t.el.a.head_args(op), (N::Global(id, _), _) if id == self.t.id("Owning::Op::write_block")) { continue }
                self.blocks_in(args[3])?
            } else if is("Code::repeat") { todo.push(args[4]); self.blocks_in(args[3])? }
            else if is("Code::call") {
                let routines = [Some(self.t.id("NativeCode")), self.t.optional("AskingCode")].map(|id| id.map(|id| id + 2));
                let theirs = match self.t.el.a.head_args(args[2]) {
                    (N::Global(id, _), of) if routines.contains(&Some(id)) && let N::Global(id, _) = self.t.el.a.get(of[2]) => {
                        let ty = self.native_of(id)?.1;
                        let ctx = std::mem::take(&mut self.t.ctx);
                        let shape = self.shape(ty)?;
                        self.t.ctx = ctx;
                        self.uses_up(&Callee::Native(id), &shape)?
                    }
                    _ => Rc::new(own.to_vec()),
                };
                self.blocks_in(args[3])?.into_iter().filter(|at| theirs.contains(&at.0)).collect()
            } else { todo.extend([args[3], args[4]]); continue };
            for (_, at) in gone { if at < count && !out.contains(&at) { out.push(at); } }
        }
        out.sort_unstable();
        Ok(out)
    }

    /// The blocks in a list of places: which one of the list, and which place.
    fn blocks_in(&mut self, places: Local) -> Result<Vec<(usize, usize)>> {
        let (mut out, mut rest, mut i) = (vec![], places, 0);
        loop {
            rest = self.t.whnf(rest)?;
            let (N::Global(..), row) = self.t.el.a.head_args(rest) else { return Ok(out) };
            let place = self.t.whnf(row[2])?;
            let (_, place) = self.t.el.a.head_args(place);
            if self.type_named(place[1])?.is_block() && let Some(at) = self.literal(place[2])? { out.push((i, at as usize)); }
            (rest, i) = (row[3], i + 1);
        }
    }

    /// Call a function that has native code. All that the proof uses of it is
    /// what it returns.
    pub(super) fn call(&mut self, f: Local, by: Callee, args: Vec<Src>, line: &mut Line, dest: &Dest) -> Result<Read> {
        let a = match by {
            Callee::Native(id) => {
                if !self.called.contains(&id) { self.called.push(id); }
                self.native_of(id)?.1
            }
            Callee::Itself(_) => self.recursion.as_ref().unwrap().ty,
        };
        let ctx = self.t.ctx.clone();
        self.t.ctx.clear();
        let shape = self.shape(a)?;
        self.t.ctx = ctx;
        if args.len() != shape.params.len() { let x = args.iter().try_fold(f, |f, a| { let a = self.t.term(a)?; self.t.apply(f, &[a]) })?; return self.refuse(x, "this function is given too few or too many arguments") }
        let uses = self.uses_up(&by, &shape)?;
        // Arguments first.
        let (mut value, mut terms, mut at, mut values) = (f, vec![], vec![], vec![]);
        for (i, arg) in args.iter().enumerate() {
            let ty = self.over_terms(shape.params[i], &terms)?;
            let x = if shape.uses[i].is_empty() { self.t.term(arg)? } else {
                let held = self.value(&Exp { head: arg.clone(), args: vec![] }, ty, line)?;
                at.extend(held.at);
                self.held(held.term)?
            };
            for (y, _) in self.parts(ty, x)? { values.push(y); }
            value = self.t.apply(value, &[x])?;
            terms.push(x);
        }
        // Those that it only reads first: another input can be the same block, and that one is changed.
        for good in [false, true] {
            for (j, x) in at.iter_mut().enumerate() { if uses.contains(&j) == good { *x = self.block_at(*x, good, line)?; } }
        }
        let (p, ts, env) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?);
        let routine = match by { Callee::Native(id) => self.part(id, 0)?, Callee::Itself(_) => self.recursion.as_ref().unwrap().routine };
        let labels = match &dest.to { To::Label(k) => vec![*k], To::Each(ks) => ks.to_vec(), To::Turn { .. } | To::Or { .. } => unreachable!() };
        let routes = self.t.routes(&dest.outs, &labels, &shape.ways)?;
        let places = self.t.places(ts, &at)?;
        let given = self.t.tuple(&shape.us, &values)?;
        // What it returns, and that this is where the labels lead.
        let result = self.over_terms(shape.result, &terms)?;
        let there = Shape { result, params: vec![], uses: vec![], ways: shape.ways.clone(), us: vec![], choice: shape.choice };
        let returns = self.results(&there)?;
        let x = self.out(&returns, value)?;
        let r = self.out(dest, value)?;
        let left = self.t.left(dest.ways)?;
        let to = match self.choice(result)? {
            None => self.t.refl(left, r)?,
            Some((ty, ctors)) => {
                let route = |me: &mut Self, v: Local| -> Result<(Local, Local)> {
                    let x = me.out(&returns, v)?;
                    let x = me.t.call("route", &[dest.ways, returns.ways, routes, x])?;
                    Ok((x, me.out(dest, v)?))
                };
                self.t.ctx.push(ty);
                let v = self.t.var(0)?;
                let (x, y) = route(self, v)?;
                let same = self.t.put(N::Id(left, x, y))?;
                let motive = self.t.leave(same)?;
                let mut to = self.recursor_of(ty, motive)?;
                for (ctor, domains, _) in &ctors {
                    let mut v = *ctor;
                    for &a in domains { self.t.ctx.push(a); let x = self.t.var(0)?; v = self.t.shift(v, 1)?; v = self.t.apply(v, &[x])?; }
                    let (_, y) = route(self, v)?;
                    let mut arm = self.t.refl(left, y)?;
                    for _ in domains { arm = self.t.leave(arm)?; }
                    to = self.t.apply(to, &[arm])?;
                }
                self.t.apply(to, &[value])?
            }
        };
        // Why it returns that.
        let small = self.small_all(&shape.us, &values)?;
        self.t.ctx.push(small);
        // One that asks for memory may stop.
        let stops = match by { Callee::Native(id) => self.askers.contains(&id), Callee::Itself(_) => self.t.asks };
        let does = match by {
            Callee::Native(id) => self.does(id, &shape, &terms, &values)?,
            Callee::Itself(less) => self.does_again(&less, &terms)?,
        };
        let does = self.t.leave(does)?;
        let is = self.t.has_all(ts, env, &at, &values)?;
        let code = self.t.call("Code::call", &[dest.ways, ts, routine, places, routes])?;
        let of = [p, dest.ways, ts, routine, places, routes, env, given, x, r];
        let proof = if stops {
            let claim = self.claim(dest, value)?;
            let up = self.claimed_after(&returns, x, claim, dest, value, result, &line.scope)?;
            self.t.call("or_call", &[&of[..], &[claim, is, does, to, up]].concat())?
        } else { self.t.call("read_call", &[&of[..], &[is, does, to]].concat())? };
        self.done_or(stops, code, proof, value, dest)
    }

    /// What a function with native code returns, in a context that ends with
    /// what `small_all` says of the arguments.
    fn does(&mut self, native: u32, shape: &Shape, terms: &[Local], values: &[Local]) -> Result<Local> {
        let level = self.t.level();
        let mut needs = self.t.var(level - 2)?;
        let index = self.called.iter().position(|&i| i == native).unwrap();
        for i in 0..=index {
            let one = self.need(self.called[i], level - 1)?;
            let later = self.needs_after(i + 1, level - 1)?;
            let part = if i == index { "Pair::fst" } else { "Pair::snd" };
            needs = self.t.call(part, &[one, later, needs])?;
        }
        let (n, a, f) = self.native_of(native)?;
        let p = self.t.var(level - 1)?;
        let [found, needed] = if self.askers.contains(&native) { ["LinkedAsking::found", "LinkedAsking::needs"] } else { ["LinkedCode::found", "LinkedCode::needs"] };
        let has = self.t.call(found, &[a, f, n, p, needs])?;
        let more = self.t.call(needed, &[a, f, n, p, needs])?;
        let right = self.part(native, 4)?;
        let mut does = self.t.apply(right, &[p, has, more])?;
        let s = self.t.var(0)?;
        let values1 = values.iter().map(|&x| self.t.shift(x, 1)).collect::<Result<Vec<_>>>()?;
        let mut from = 0;
        for (i, &x) in terms.iter().enumerate() {
            let x = self.t.shift(x, 1)?;
            does = self.t.apply(does, &[x])?;
            let n = shape.uses[i].len();
            if n == 0 { continue }
            let parts: Vec<_> = (0..n).map(|k| (s, from + k, shape.us.len())).collect();
            let fits = self.fits_from(&shape.us, &values1, from, n, &parts)?;
            does = self.t.apply(does, &[fits])?;
            from += n;
        }
        Ok(does)
    }

    /// The same for the function that is being read.
    fn does_again(&mut self, less: &Src, terms: &[Local]) -> Result<Local> {
        let own = self.recursion.clone().unwrap();
        let args = terms.iter().map(|&x| self.t.shift(x, 1)).collect::<Result<Vec<_>>>()?;
        let mut m = own.measure.f;
        for i in 0..own.measure.level { let y = if i < AGAIN { Local::NAT } else { args[i - AGAIN] }; m = self.t.apply(m, &[y])?; }
        let m = self.t.el.a.beta(m)?;
        let m = self.t.copy(m)?;
        let (mine, k) = (self.t.at(own.measure)?, self.entry(BOUND)?);
        let (less, now) = (self.t.term(less)?, self.entry(AGAIN + own.count)?);
        let below = self.t.call("descend", &[m, mine, k, less, now])?;
        let (smaller, s) = (self.entry(SMALLER)?, self.t.var(0)?);
        let does = self.t.apply(smaller, &args)?;
        self.t.apply(does, &[below, s])
    }

    fn needs_after(&mut self, from: usize, by: usize) -> Result<Local> {
        let mut out = self.t.put(N::Unit(0))?;
        for i in (from..self.called.len()).rev() {
            let one = self.need(self.called[i], by)?;
            out = self.t.call("Pair", &[one, out])?;
        }
        Ok(out)
    }

    /// `small_all` for some of the values, out of that for all of them.
    pub(super) fn fits_from(&mut self, us: &[Ty], xs: &[Local], from: usize, n: usize, parts: &[(Local, usize, usize)]) -> Result<Local> {
        let mut out = self.t.put(N::Triv(0))?;
        for i in (from..from + n).rev() {
            let mut s = parts[i - from].0;
            for j in 0..=i {
                let (a, b) = (self.small(us[j], xs[j])?, self.small_all(&us[j + 1..], &xs[j + 1..])?);
                s = self.t.call(if j == i { "Pair::fst" } else { "Pair::snd" }, &[a, b, s])?;
            }
            let (a, b) = (self.small(us[i], xs[i])?, self.small_all(&us[i + 1..from + n], &xs[i + 1..from + n])?);
            out = self.t.call("Pair::mk", &[a, b, s, out])?;
        }
        Ok(out)
    }

    /// A term over parameters, for these arguments.
    pub(super) fn over_terms(&mut self, x: Local, args: &[Local]) -> Result<Local> {
        let mut env = self.t.src(x);
        for &a in args { env = self.t.bind(&env, x, a); }
        self.t.term(&env)
    }
}
