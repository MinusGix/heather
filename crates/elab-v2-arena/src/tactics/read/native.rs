//! Whole functions: how they are called, their proof, and calls of others.
use super::*;

/// A function type, taken apart: its parameters, each over the ones before,
/// the result over all of them, and how the function is called.
pub(super) struct Shape { pub params: Vec<Local>, pub uses: Vec<Vec<Ty>>, result: Local, ways: Vec<Vec<Ty>>, pub us: Vec<Ty>, choice: bool }

/// The fields of a `NativeCode` or `NativeCodeOn`.
pub(super) struct Made { pub name: Local, routine: Local, how: Local, pub code: Local, foreigns: Local, pub needs: Local, pub right: Local }

/// An entry in `Reader::called`: a pure `Native` callee, a `NativeOn` callee, or an `extern C fn`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum CalledEntry {
    Native(u32),
    NativeOn(u32),
    ExternC(u32),
}

/// A registered native specialization: `λ (x_0: T_0) … (x_{binders-1}: T_{binders-1}) => head(given…)`.
#[derive(Clone)]
pub(super) struct Registered { pub binders: usize, pub given: Vec<Local>, pub id: u32 }

/// A function that calls itself. It is read from its equation
/// `f(xs) == step(xs, callback)`, where `callback` takes arguments and the
/// proof that they are smaller, and gives `f` of them. The context has `k`, what holds of all calls
/// with a measure below `k`, and after the parameters that theirs is below `k + 1`.
#[derive(Clone)]
pub(super) struct Recursion { pub f: Local, pub ty: Local, pub count: usize, pub callback: Fun, routine: Local, measure: Fun }

/// The step of such a function, with its type, the equation, and what the
/// equation leaves out of the step. In all of them the types of a generic one come before the arguments.
#[derive(Clone, Copy)]
struct Unfolding { f: Local, step: u32, same: u32, agrees: u32, ty: Local, says: Local }

/// `step(xs, callback)` for some arguments, and what is in it.
struct Unfolded { right: Local, callback: Local, measure: Local, less: Local }

impl Reader<'_, '_, '_> {
    /// How many entries of the context come before the parameters (without recursion).
    fn alone_slots(&self) -> usize { if self.foreign_mode { 3 } else { 2 } }
    /// How many entries of the context come before the parameters (with recursion).
    fn again_slots(&self) -> usize { self.alone_slots() + 2 }
    /// Where `k` and what holds below it are.
    fn bound_slot(&self) -> usize { self.alone_slots() }
    fn smaller_slot(&self) -> usize { self.alone_slots() + 1 }

    /// Whether a function is made of a step, since it calls itself.
    pub(super) fn has_step(&self, id: u32) -> bool { self.steps_of(id).is_some() }

    /// What `decreases` made for a function: its step, the equation, and what that leaves out.
    pub(super) fn steps_of(&self, id: u32) -> Option<[u32; 3]> {
        let module = &self.t.el.module;
        let name = module.global_name(id);
        let find = |end: &str| match module.origin(id) {
            Some(home) => module.lookup_unscoped(&format!("{home}::{name}{end}")).or_else(|| module.lookup_unscoped(&format!("{name}{end}"))).filter(|&i| module.origin(i) == Some(home)),
            None => module.lookup_unscoped(&format!("{name}{end}")),
        };
        Some([find("#step")?, find("_eq")?, find("#agrees")?])
    }

    /// Split `λ (x_0: T_0) … (x_{k-1}: T_{k-1}) => Global(id, ls)(given…)` into `(doms, id, ls, given)`.
    pub(super) fn split_native(&self, mut f: Local) -> Option<(Vec<Local>, u32, u32, Vec<Local>)> {
        let mut doms = vec![];
        while let N::Lam(dom, body) = self.t.el.a.get(f) {
            doms.push(dom);
            f = body;
        }
        let (N::Global(id, ls), given) = self.t.el.a.head_args(f) else { return None };
        Some((doms, id, ls, given))
    }

    /// Full arguments to the underlying global function when `f` is applied to `xs`.
    fn full_args(&mut self, f: Local, xs: &[Local]) -> Result<Vec<Local>> {
        let Some((doms, _, _, given)) = self.split_native(f) else { unreachable!() };
        let k = doms.len();
        let mut out = Vec::with_capacity(given.len() + xs.len() - k);
        for g in given { out.push(if k == 0 { g } else { self.over_terms(g, &xs[..k])? }); }
        out.extend_from_slice(&xs[k..]);
        Ok(out)
    }

    /// The same with their types. `f` is a function, or a generic one with its types.
    fn unfolding(&mut self, f: Local) -> Result<Option<Unfolding>> {
        let Some((_, id, _, _)) = self.split_native(f) else { return Ok(None) };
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
        let (ways, choice) = if let Some((a, b)) = self.paired_choice(rest)? {
            let (_, ctors) = self.choice(a)?.unwrap();
            let state = self.parts_types(b)?;
            let ways = ctors.into_iter().map(|(_, _, mut slots)| {
                slots.extend_from_slice(&state);
                slots
            }).collect();
            (ways, true)
        } else { match self.choice(rest)? {
            Some((_, ctors)) => (ctors.into_iter().map(|c| c.2).collect(), true),
            None => (vec![self.parts_types(rest)?], false),
        }};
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
        let answer = if let Some((a, b)) = self.paired_choice(shape.result)? {
            if let Some(ty) = self.lost(b)? { return self.not_given(ty) }
            a
        } else { shape.result };
        match self.choice(answer)? {
            None => if let Some(ty) = self.lost(answer)? { return self.not_given(ty) },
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
            return self.dest(shape.ways.clone(), To::Label(0), shape.result, put)
        }
        if let Some((a, b)) = self.paired_choice(shape.result)? {
            let out = self.paired_out(shape.result, a, b, &shape.ways)?;
            let labels = (0..shape.ways.len()).collect::<Vec<_>>();
            return self.dest_of(shape.ways.clone(), To::Each(labels.into()), out)
        }
        let (ty, ctors) = self.choice(shape.result)?.unwrap();
        let ways = self.t.ways(shape.ways.iter())?;
        let left = self.t.left(ways)?;
        let out = self.by_choice(ty, left, &ctors, |me, k, fields| {
            let xs = me.handed(&ctors[k].1, fields, fields.len())?;
            let xs = me.t.tuple(&ctors[k].2, &xs)?;
            me.leaving(&shape.ways, k, xs)
        })?;
        self.dest_of(shape.ways.clone(), To::Each((0..ctors.len()).collect::<Vec<_>>().into()), out)
    }

    /// Native code for `f`, as a term of type `Native(f)` or `NativeOn(f)`.
    pub(super) fn native(&mut self, a: Local, f: Local) -> Result<Local> {
        let Some((doms, id, _, given)) = self.split_native(f) else { return self.refuse(f, "it has no name. Define the function first") };
        let binders = doms.len();
        if given.iter().any(|&x| self.t.el.a.loose(x) > binders as u32) { return self.refuse(f, "it is given something that isn't known here") }
        if binders > 0 {
            for i in 0..binders {
                let mut used = false;
                for &x in &given { used = used || self.t.el.a.depends_on(x, i as u32, self.t.d)?; }
                if !used { return self.refuse(f, "it has a parameter that isn't used in what it specializes") }
            }
        }
        self.not_spec(id)?;
        if let Some(all) = self.natives.get_mut(&id) { all.retain(|x| x.binders != binders || x.given != given); }
        let mut what = String::new();
        if binders > 0 {
            let mut ds = vec![];
            for &d in &doms {
                ds.push(self.in_full(d)?);
                self.t.ctx.push(d);
            }
            what.push_str(&format!("({})=>", ds.join(", ")));
        }
        if !given.is_empty() {
            let types = given.iter().map(|&x| self.in_full(x)).collect::<Result<Vec<_>>>()?.join(", ");
            what.push_str(&format!("<{types}>"));
        }
        self.t.ctx.clear();
        let name = self.named(id, &what)?;
        let Made { routine, how, code, foreigns, needs, right, .. } = self.function(a, f, name)?;
        if self.foreign_mode {
            self.t.call("NativeCodeOn::mk", &[a, f, routine, how, code, foreigns, needs, right])
        } else {
            self.t.call("NativeCode::mk", &[a, f, routine, how, code, needs, right])
        }
    }

    /// The code of the closed function `f`, whose routine gets this name.
    pub(super) fn function(&mut self, a: Local, f: Local, name: Local) -> Result<Made> {
        // `NativeCode` is about functions between values.
        if self.t.el.carrier_level(a, 0)? != 0 {
            let f = self.t.show(f);
            return Err(err(format!("`read` can't make code for `{f}`: it takes or gives types, and there are none at run time. If it works for any type, say which one you want, as in `Native(twice<Output>)`")))
        }
        // The context of all that follows: `[env: ForeignEnv]?`, `p: Program`, `needs`,
        // for a recursion `k` and `smaller`, and the parameters.
        let foreign_env = if self.foreign_mode { Some(self.t.global("ForeignEnv")?) } else { None };
        let program = self.t.global("Program")?;
        if let Some(env_ty) = foreign_env { self.t.ctx.push(env_ty); }
        self.t.ctx.push(program);
        let (needs_in_ctx, needs_closed) = self.build_needs(program)?;
        self.t.ctx.push(needs_in_ctx);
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
        if let Some((doms, id, _, _)) = self.split_native(f) {
            self.root = Some(id);
            if doms.is_empty() {
                let ast = self.t.el.ast;
                self.t.names = match self.t.el.module.written_as(ast, id) {
                    Some((root, _)) if let crate::Item::Fn(h, ..) = &ast[root].kind.item => h.params.iter().map(|p| ast[p.kind.name.kind].to_owned()).collect(),
                    _ => vec![],
                };
            }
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
        let dest = self.results(&shape)?;
        let routine = self.routine(name, &shape, &dest)?;
        let read = match equation {
            None => self.tail(e, shape.result, scope, &dest)?,
            Some(of) => {
                let Unfolded { right, callback, measure, less } = self.unfolded(f, of, count)?;
                self.recursion = Some(Recursion { f, ty: a, count, callback: self.t.name(callback)?, routine, measure: self.t.name(measure)? });
                let bound = self.entry(self.bound_slot())?;
                let bound = self.t.put(N::Succ(bound))?;
                let below = self.t.apply(less, &[measure, bound])?;
                self.t.ctx.push(below);
                let (x, y, ty) = (self.t.shift(whole, 1)?, self.t.shift(right, 1)?, self.t.shift(shape.result, 1)?);
                let params = (0..count).rev().map(|i| self.t.var(i + 1)).collect::<Result<Vec<_>>>()?;
                let xs = self.full_args(f, &params)?;
                let same = self.t.global_id(of.same)?;
                let same = self.t.apply(same, &xs)?;
                let callback = self.t.shift(callback, 1)?;
                let same = self.step_is(of, callback, same, [ty, x, y], &xs)?;
                let e = self.t.exp(y);
                let rest = self.tail(e, ty, scope.clone(), &dest)?;
                let (p, env, out, h, y) = (self.program()?, self.t.at(scope.env)?, self.t.at(dest.out)?, self.t.at(rest.proof)?, self.t.at(rest.value)?);
                let proof = self.call_read("read_same", &[ty], &[p, dest.ways, scope.ts, rest.code, env, out, x, y, same, h])?;
                self.done(rest.code, proof, x, &dest)?
            }
        };

        if let Some(rec) = self.recursion.as_ref() && shape.us.iter().any(|t| t.is_block()) {
            let self_name = self.routine_name(rec.routine)?;
            let own = self.own_uses.clone();
            self.own_uses = Rc::new(self.used_in(read.code, self_name, shape.us.len(), &own)?);
        }

        // Its proof, for the arguments in the context.
        let us = self.t.tys(&shape.us)?;
        let ty = self.t.global("Ty")?;
        let start = self.t.call("Table::of_list", &[ty, us])?;
        let code_ty = self.t.el.module.built_by(self.t.id("Code::jump")).unwrap();
        let code_ty = self.t.global_id(code_ty)?;
        let code_ty = self.t.apply(code_ty, &[dest.ways, start])?;
        // `λ [env] p found needs …`
        let mut vars = if let Some(env_ty) = foreign_env {
            self.t.ctx = vec![env_ty, program];
            let found = self.found(routine, code_ty, read.code, 0)?;
            self.t.ctx.push(found);
            let shifted = self.over(needs_in_ctx, &[0, 1])?;
            self.t.ctx.push(shifted);
            vec![0, 1, 3]
        } else {
            self.t.ctx = vec![program];
            let found = self.found(routine, code_ty, read.code, 0)?;
            self.t.ctx.push(found);
            let shifted = self.over(needs_in_ctx, &[0])?;
            self.t.ctx.push(shifted);
            vec![0, 2]
        };
        let mut every = None;
        if let Some(smaller) = smaller {
            every = Some(self.every(smaller, &shape, routine, &values, &read)?);
        }
        // No parameter or result mentions what a recursion has in between.
        if every.is_some() { vars.extend([0; 2]); }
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
                let args = vars[self.again_slots()..].iter().map(|&j| self.entry(j)).collect::<Result<Vec<_>>>()?;
                let m = self.unfolded_at(f, equation.unwrap(), &args)?.measure;
                let (every, next) = (self.t.at(every)?, self.t.put(N::Succ(m))?);
                let x = self.t.apply(every, &[next])?;
                let below = self.t.call("below_next", &[m])?;
                let x = self.t.apply(x, &args)?;
                self.t.apply(x, &[below, small])?
            }
        };
        while self.t.level() > 0 { right = self.t.leave(right)?; }
        let foreigns = if self.foreign_mode {
            let mut specs = Vec::new();
            for entry in self.called.clone() {
                if let CalledEntry::ExternC(id) = entry {
                    specs.push(self.foreign_spec(id)?.1);
                }
            }
            let fs_ty = self.t.global("ForeignSpec")?;
            self.t.list_of(fs_ty, &specs)?
        } else {
            Local::NAT
        };
        let how = self.passing(a, &shape, &dest)?;
        Ok(Made { name, routine, how, code: read.code, foreigns, needs: needs_closed, right })
    }

    /// The name of a routine for a function. It only has to differ from those of others.
    pub(super) fn named(&mut self, id: u32, what: &str) -> Result<Local> {
        let module = &self.t.el.module;
        let name = format!("{}::{}{what}", module.origin(id).unwrap_or_default(), module.global_name(id));
        let digest = crate::sha::digest(name.as_bytes());
        self.t.put(N::Lit(u64::from_be_bytes(digest[..8].try_into().unwrap())))
    }

    /// A term with the full names of all that it mentions. Two different ones are written in two ways.
    fn in_full(&mut self, x: Local) -> Result<String> {
        let (head, args) = self.t.el.a.head_args(x);
        let mut out = match head {
            N::Global(id, _) => format!("{}::{}", self.t.el.module.origin(id).unwrap_or_default(), self.t.el.module.global_name(id)),
            N::Var(i) => format!("#{i}"),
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

    /// `Returns(p)(routine, given, left)` or `ReturnsOn(env.fe, p)(routine, given, left)`.
    fn right(&mut self, shape: &Shape, routine: Local, read: &Read, given: &[Local], small: Local, vars: &[usize]) -> Result<Local> {
        let (v, x, h) = (self.t.tuple(&shape.us, given)?, self.along(read.left, vars)?, self.along(read.proof, vars)?);
        if self.foreign_mode {
            let (env, p, found) = (self.entry(0)?, self.entry(1)?, self.entry(2)?);
            self.t.call("native_on_right", &[env, p, routine, read.code, found, v, x, small, h])
        } else {
            let (p, found) = (self.entry(0)?, self.entry(1)?);
            self.t.call("native_right", &[p, routine, read.code, found, v, x, small, h])
        }
    }

    // Recursion.

    /// The step for the last `count` entries of the context.
    fn unfolded(&mut self, f: Local, of: Unfolding, count: usize) -> Result<Unfolded> {
        let xs = (0..count).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
        self.unfolded_at(f, of, &xs)
    }

    fn unfolded_at(&mut self, f: Local, of: Unfolding, xs: &[Local]) -> Result<Unfolded> {
        let xs = self.full_args(f, xs)?;
        let xs = &xs[..];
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

    /// In `[(env,) p, needs, k]`: the routine returns what the function gives whenever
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
        let bound = self.entry(self.bound_slot())?;
        let below = self.t.apply(less, &[measure, bound])?;
        let small = self.small_all(&shape.us, &values)?;
        let (p, v, x) = (self.program()?, self.t.tuple(&shape.us, &values)?, self.out(&dest, whole)?);
        let returns = if self.foreign_mode {
            let fe = self.foreign()?;
            self.t.call("ReturnsOn", &[fe, p, routine, v, x])?
        } else {
            self.t.call("Returns", &[p, routine, v, x])?
        };
        let mut out = self.t.shift(returns, 2)?;
        let small = self.t.shift(small, 1)?;
        out = self.t.put(N::Pi(small, out))?;
        out = self.t.put(N::Pi(below, out))?;
        for _ in 0..count { let ty = self.t.ctx.pop().unwrap(); out = self.t.put(N::Pi(ty, out))?; }
        Ok(out)
    }

    /// In `[(env,) p, found, needs]`: a function of `k` that proves `smaller`, by
    /// induction on `k`.
    fn every(&mut self, smaller: Local, shape: &Shape, routine: Local, values: &[Local], read: &Read) -> Result<Fun> {
        let count = shape.params.len();
        let prefix: &[usize] = if self.foreign_mode { &[0, 1, 3] } else { &[0, 2] };
        let level = self.t.level();
        self.t.ctx.push(Local::NAT);
        let mut motive_vars = prefix.to_vec();
        motive_vars.push(level);
        let body = self.over(smaller, &motive_vars)?;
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
        let vars: Vec<_> = prefix.iter().copied().chain(level..=level + 2 + count).collect();
        let given = values.iter().map(|&x| self.over_from(x, self.again_slots() + count, &vars)).collect::<Result<Vec<_>>>()?;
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
            let before = if self.recursion.is_some() { self.again_slots() } else { self.alone_slots() };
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

    /// Build both the `needs` proposition in the current context (`[p]` or `[env, p]`) and the
    /// closed `needs` function (`Program → Sort` or `Foreign → Program → Sort`) for the struct field.
    fn build_needs(&mut self, program: Local) -> Result<(Local, Local)> {
        if !self.foreign_mode {
            let p = self.t.var(0)?;
            let body = self.needs_at(None, p)?;
            let closed = self.t.lam(program, body)?;
            return Ok((body, closed))
        }
        let fe = self.foreign()?;
        let p = self.program()?;
        let body_in_ctx = self.needs_at(Some(fe), p)?;
        let foreign_ty = self.t.global("Foreign")?;
        let saved = std::mem::replace(&mut self.t.ctx, vec![foreign_ty, program]);
        let closed = (|| {
            let (fe2, p2) = (self.t.var(1)?, self.t.var(0)?);
            let body2 = self.needs_at(Some(fe2), p2)?;
            let inner = self.t.lam(program, body2)?;
            self.t.lam(foreign_ty, inner)
        })();
        self.t.ctx = saved;
        Ok((body_in_ctx, closed?))
    }

    fn needs_at(&mut self, fe: Option<Local>, p: Local) -> Result<Local> {
        self.needs_after_at(0, fe, p)
    }

    fn needs_after_at(&mut self, from: usize, fe: Option<Local>, p: Local) -> Result<Local> {
        let mut out = self.t.put(N::Unit(0))?;
        for i in (from..self.called.len()).rev() {
            let one = self.need(self.called[i], fe, p)?;
            out = self.t.call("Pair", &[one, out])?;
        }
        Ok(out)
    }

    /// The function that a native declaration is for, its type, and whether it is `NativeCodeOn`.
    pub(super) fn native_of(&mut self, id: u32) -> Result<(Local, Local, Local, bool)> {
        let (n, ty) = {
            let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "invalid native")?;
            (self.t.global_id(id)?, self.t.el.a.import(self.t.el.module, ty, 0, 0)?)
        };
        let ty = self.t.copy(ty)?;
        let ty = self.t.whnf(ty)?;
        let (head, args) = self.t.el.a.head_args(ty);
        let is_on = matches!(head, N::Global(g, _) if g == self.t.id("NativeCodeOn"));
        Ok((n, args[0], args[1], is_on))
    }

    fn part(&mut self, id: u32, k: u32) -> Result<Local> {
        let (n, a, f, is_on) = self.native_of(id)?;
        let base = self.t.id(if is_on { "NativeCodeOn" } else { "NativeCode" });
        let proj = self.t.global_id(base + 2 + k)?;
        self.t.apply(proj, &[a, f, n])
    }

    /// One conjunct in `needs`, given `fe` (when in `foreign_mode`) and `p`.
    fn need(&mut self, entry: CalledEntry, fe: Option<Local>, p: Local) -> Result<Local> {
        match entry {
            CalledEntry::Native(id) => {
                let (n, a, f, _) = self.native_of(id)?;
                self.t.call("LinkedCode", &[a, f, n, p])
            }
            CalledEntry::NativeOn(id) => {
                let (n, a, f, _) = self.native_of(id)?;
                self.t.call("LinkedCodeOn", &[a, f, n, fe.unwrap(), p])
            }
            CalledEntry::ExternC(id) => {
                let (_, spec) = self.foreign_spec(id)?;
                self.t.call("HasForeign", &[spec, fe.unwrap(), p])
            }
        }
    }

    /// Synthesize and cache `(routine, ForeignSpec)` for an `extern C fn` declaration.
    fn foreign_spec(&mut self, id: u32) -> Result<(Local, Local)> {
        if let Some(&cached) = self.foreign_specs.get(&id) { return Ok(cached) }
        let saved = std::mem::take(&mut self.t.ctx);
        let res = self.foreign_spec_inner(id);
        self.t.ctx = saved;
        let pair = res?;
        self.foreign_specs.insert(id, pair);
        Ok(pair)
    }

    fn foreign_spec_inner(&mut self, id: u32) -> Result<(Local, Local)> {
        let f = self.t.global_id(id)?;
        let a = self.type_of(id)?;
        if self.t.el.carrier_level(a, 0)? != 0 {
            return self.refuse(f, "an `extern C fn` cannot be generic or take/return types");
        }
        let shape = self.shape(a)?;
        self.nothing_lost(&shape)?;
        let lends = self.t.el.module.lends.get(&id).cloned();
        let lent_indices: Vec<usize> = match &lends {
            Some(l) => (0..shape.params.len()).filter(|&i| l.lent(i)).collect(),
            None => vec![],
        };
        let mut_count = lent_indices.len();
        for &u in &shape.us {
            if !matches!(u, Ty::Word(_) | Ty::Bit | Ty::Buffer(_)) {
                return self.refuse(f, "an `extern C fn` parameter must be a C ABI scalar (`u8`/`u16`/`u32`/`u64`/`Bool`), `List<uN>` (read-only or `&mut`), `Unit`, or plain struct of those");
            }
        }
        if shape.ways.is_empty() {
            return self.refuse(f, "an `extern C fn` cannot have an uninhabited return type");
        }
        let c_ret_count = if mut_count == 0 {
            for way in &shape.ways {
                for &u in way {
                    if !matches!(u, Ty::Word(_) | Ty::Bit) {
                        return self.refuse(f, "an `extern C fn` return type must consist of C ABI scalars (`u8`/`u16`/`u32`/`u64`/`Bool`), `Unit`, or plain structs/enums of those (no returned `List<uN>`)");
                    }
                }
            }
            let ret_words = if shape.ways.len() == 1 {
                shape.ways[0].len()
            } else {
                1 + shape.ways.iter().map(|w| w.len()).max().unwrap_or(0)
            };
            if ret_words > 2 {
                return self.refuse(f, "an `extern C fn` can return at most 2 machine words in registers under the SysV AMD64 C ABI");
            }
            0
        } else {
            if shape.ways.len() != 1 || shape.ways[0].len() < mut_count {
                return self.refuse(f, "an `extern C fn` with `&mut` parameters must have a single-way C ABI return type (scalars, `Bool`, `Unit`, or plain structs of those)");
            }
            let c_ret_count = shape.ways[0].len() - mut_count;
            let (c_ret_tys, trail_tys) = shape.ways[0].split_at(c_ret_count);
            for &u in c_ret_tys {
                if !matches!(u, Ty::Word(_) | Ty::Bit) {
                    return self.refuse(f, "an `extern C fn` return type must consist of C ABI scalars (`u8`/`u16`/`u32`/`u64`/`Bool`), `Unit`, or plain structs of those (no returned `List<uN>`)");
                }
            }
            if c_ret_tys.len() > 2 {
                return self.refuse(f, "an `extern C fn` can return at most 2 machine words in registers under the SysV AMD64 C ABI");
            }
            if c_ret_tys.len() + 2 * mut_count > 9 {
                return self.refuse(f, "an `extern C fn` with `&mut List<uN>` parameters exceeds Heather's 9-register return limit");
            }
            for (r, &param_idx) in lent_indices.iter().enumerate() {
                let param_ok = matches!(shape.uses[param_idx].as_slice(), [Ty::Buffer(w)] if trail_tys[r] == Ty::Buffer(*w));
                if !param_ok {
                    return self.refuse(f, "an `extern C fn` `&mut` parameter must be `&mut List<u8>`, `&mut List<u16>`, `&mut List<u32>`, or `&mut List<u64>`");
                }
            }
            c_ret_count
        };

        // Reconstruct the Heather arguments from `v: Vals(shape.us)` so `does(v) = Some(out(f(args...)))`.
        self.t.ctx.clear();
        let vals_ty = self.t.vals(&shape.us)?;
        self.t.ctx.push(vals_ty);
        let v = self.t.var(0)?;
        let mut parts = self.unpaired(&shape.us, v)?.into_iter().map(|x| self.t.name(x)).collect::<Result<Vec<_>>>()?.into_iter();
        let mut terms = Vec::with_capacity(shape.params.len());
        for (i, &param) in shape.params.iter().enumerate() {
            let ty = self.over_terms(param, &terms)?;
            let mut mine = parts.by_ref().take(shape.uses[i].len()).collect::<Vec<_>>().into_iter();
            let made = self.built(ty, None, &mut mine, &mut |me, ty, _| {
                let ty_w = me.t.whnf(ty)?;
                if matches!(me.t.el.a.get(ty_w), N::Unit(0)) {
                    return me.t.put(N::Triv(0));
                }
                Err(err("`read`: `extern C fn` parameters cannot contain proofs or erased non-Unit fields"))
            })?;
            let Some(built_arg) = made else {
                return self.refuse(f, "an `extern C fn` parameter type cannot be reconstructed from C ABI values (only scalars, `Bool`, `List<uN>`, `Unit`, and plain structs of those are supported)");
            };
            terms.push(self.t.at(built_arg)?);
        }
        let call_val = self.t.apply(f, &terms)?;
        let result_ty = self.over_terms(shape.result, &terms)?;
        let there = Shape { result: result_ty, params: vec![], uses: vec![], ways: shape.ways.clone(), us: vec![], choice: shape.choice };
        let dest = self.results(&there)?;
        let left_val = self.out(&dest, call_val)?;

        // `keeps: (v: Vals(params)) → small_all(params)(v) → small_left(ways)(left_val)`
        let us_list = self.t.tys(&shape.us)?;
        let small_ty = self.t.call("small_all", &[us_list, v])?;
        self.t.ctx.push(small_ty);
        let keeps_body = if mut_count == 0 {
            let left_val1 = self.t.shift(left_val, 1)?;
            let bool_ty = self.t.global_id(self.boolean)?;
            let yes = self.bit(true)?;
            let plain_refl = self.t.refl(bool_ty, yes)?;
            self.t.call("small_left_of_plain", &[dest.ways, plain_refl, left_val1])?
        } else {
            let v1 = self.t.var(1)?;
            let h = self.t.var(0)?;
            let in_parts = self.unpaired(&shape.us, v1)?;
            let terms1: Vec<Local> = terms.iter().map(|&t| self.t.shift(t, 1)).collect::<Result<Vec<_>>>()?;
            let call_val1 = self.t.shift(call_val, 1)?;
            let result_ty1 = self.t.shift(result_ty, 1)?;
            let out_parts: Vec<Local> = self.parts(result_ty1, call_val1)?.into_iter().map(|p| p.0).collect();
            let way = &shape.ways[0];
            let f_len = self.t.global_id(id + 1)?;
            let len_proof = self.t.apply(f_len, &terms1)?;
            let eqs: Vec<Local> = if mut_count == 1 {
                vec![len_proof]
            } else {
                let list_len_id = self.t.known("List::len")?;
                let list_len = self.t.global_id(list_len_id)?;
                let mut eq_tys = Vec::with_capacity(mut_count);
                for (r, &param_idx) in lent_indices.iter().enumerate() {
                    let Ty::Buffer(w) = way[c_ret_count + r] else { unreachable!() };
                    let elem_ty = self.t.word_type(w)?;
                    let out_len = self.t.apply(list_len, &[elem_ty, out_parts[c_ret_count + r]])?;
                    let in_len = self.t.apply(list_len, &[elem_ty, terms1[param_idx]])?;
                    eq_tys.push(self.t.put(N::Id(Local::NAT, out_len, in_len))?);
                }
                let mut tails = vec![eq_tys[mut_count - 1]; mut_count];
                for r in (0..mut_count - 1).rev() {
                    tails[r] = self.t.call("Pair", &[eq_tys[r], tails[r + 1]])?;
                }
                let mut cur = len_proof;
                let mut out_eqs = Vec::with_capacity(mut_count);
                for r in 0..mut_count {
                    if r + 1 < mut_count {
                        out_eqs.push(self.t.call("Pair::fst", &[eq_tys[r], tails[r + 1], cur])?);
                        cur = self.t.call("Pair::snd", &[eq_tys[r], tails[r + 1], cur])?;
                    } else {
                        out_eqs.push(cur);
                    }
                }
                out_eqs
            };
            let mut proofs = Vec::with_capacity(way.len());
            for _ in 0..c_ret_count {
                proofs.push(self.t.put(N::Triv(0))?);
            }
            for (r, &param_idx) in lent_indices.iter().enumerate() {
                let in_flat: usize = shape.uses[..param_idx].iter().map(|u| u.len()).sum();
                let mut in_small = h;
                for j in 0..=in_flat {
                    let (a, b) = (self.small(shape.us[j], in_parts[j])?, self.small_all(&shape.us[j + 1..], &in_parts[j + 1..])?);
                    in_small = self.t.call(if j == in_flat { "Pair::fst" } else { "Pair::snd" }, &[a, b, in_small])?;
                }
                let Ty::Buffer(w) = way[c_ret_count + r] else { unreachable!() };
                let w_term = self.t.global(w.name())?;
                proofs.push(self.t.call("small_of_len_eq", &[w_term, out_parts[c_ret_count + r], in_parts[in_flat], eqs[r], in_small])?);
            }
            let mut packed = self.t.put(N::Triv(0))?;
            for i in (0..way.len()).rev() {
                let a = self.small(way[i], out_parts[i])?;
                let b = self.small_all(&way[i + 1..], &out_parts[i + 1..])?;
                packed = self.t.call("Pair::mk", &[a, b, proofs[i], packed])?;
            }
            packed
        };
        let keeps = self.t.leave(keeps_body)?;

        // `does: (v: Vals(params)) → Option<Left(ways)>`
        let left_ty = self.t.left(dest.ways)?;
        let some = self.t.known("Some")?;
        let some = self.t.global_id(some)?;
        let does_body = self.t.apply(some, &[left_ty, left_val])?;
        let does = self.t.lam(vals_ty, does_body)?;
        let keeps = self.t.leave(keeps)?;

        let name = self.named(id, "")?;
        let routine = self.routine(name, &shape, &dest)?;
        let spec = self.t.call("ForeignSpec::mk", &[routine, does, keeps])?;
        Ok((routine, spec))
    }

    /// Which of its inputs a function that is called changes or hands on, by their number. Its code says it.
    fn uses_up(&mut self, by: &Callee, shape: &Shape) -> Result<Rc<Vec<usize>>> {
        if !shape.us.iter().any(|t| t.is_block()) { return Ok(Rc::default()) }
        let id = match *by {
            Callee::Native(id) => id,
            Callee::ExternC(_) => return Ok(Rc::default()),
            Callee::Itself(_) => return Ok(self.own_uses.clone()),
        };
        if let Some(uses) = self.uses.get(&id) { return Ok(uses.clone()) }
        let self_routine = self.part(id, 0)?;
        let self_name = self.routine_name(self_routine)?;
        let code = self.part(id, 2)?;
        let mut uses: Rc<Vec<usize>> = Rc::default();
        loop {
            let more = self.used_in(code, self_name, shape.us.len(), &uses)?;
            if more == *uses { break }
            uses = Rc::new(more);
        }
        self.uses.insert(id, uses.clone());
        Ok(uses)
    }

    /// The numeric name of a `Routine`, if it evaluates to a literal.
    fn routine_name(&mut self, routine: Local) -> Result<Option<u64>> {
        let routine = self.t.whnf(routine)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(routine) else { return Ok(None) };
        if id == self.t.id("Routine::mk") && !args.is_empty() {
            self.literal(args[0])
        } else {
            Ok(None)
        }
    }

    /// Those of the first `count` places that this code uses up on one of its ways, if a call of
    /// itself uses up `own`.
    fn used_in(&mut self, code: Local, self_name: Option<u64>, count: usize, own: &[usize]) -> Result<Vec<usize>> {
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
                if !matches!(self.t.el.a.head_args(op), (N::Global(id, _), _) if id == self.t.id("Owning::Op::write_block") || id == self.t.id("Owning::Op::clear_block")) { continue }
                self.blocks_in(args[3])?
            } else if is("Code::repeat") { todo.push(args[4]); self.blocks_in(args[3])? }
            else if is("Code::call") {
                let routine = self.t.id("NativeCode") + 2;
                let routine_on = self.t.id("NativeCodeOn") + 2;
                match self.t.el.a.head_args(args[2]) {
                    (N::Global(id, _), of) if (id == routine || id == routine_on) && let N::Global(id, _) = self.t.el.a.get(of[2]) => {
                        let ty = self.native_of(id)?.1;
                        let ctx = std::mem::take(&mut self.t.ctx);
                        let shape = self.shape(ty)?;
                        self.t.ctx = ctx;
                        let theirs = self.uses_up(&Callee::Native(id), &shape)?;
                        self.blocks_in(args[3])?.into_iter().filter(|at| theirs.contains(&at.0)).collect()
                    }
                    _ => {
                        let target_name = self.routine_name(args[2])?;
                        if target_name.is_some() && target_name == self_name {
                            self.blocks_in(args[3])?.into_iter().filter(|at| own.contains(&at.0)).collect()
                        } else {
                            // A foreign routine (e.g. `ChannelCall::{write_ch_block, take_ch_slot}`) consumes any block passed to it.
                            self.blocks_in(args[3])?
                        }
                    }
                }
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

    /// Call a function that has native code or is an `extern C fn`. All that the proof uses of it is
    /// what it returns.
    pub(super) fn call(&mut self, f: Local, by: Callee, args: Vec<Src>, line: &mut Line, dest: &Dest) -> Result<Read> {
        let a = match by {
            Callee::Native(id) => {
                let (_, ty, _, is_on) = self.native_of(id)?;
                if is_on && !self.foreign_mode {
                    return self.refuse(f, "this function calls an `extern C fn`, so its callers must be read as `NativeOn`");
                }
                let entry = if is_on { CalledEntry::NativeOn(id) } else { CalledEntry::Native(id) };
                if !self.called.contains(&entry) { self.called.push(entry); }
                ty
            }
            Callee::ExternC(id) => {
                if !self.foreign_mode {
                    return self.refuse(f, "it is an `extern C fn`, which requires `NativeOn` rather than `Native`");
                }
                self.foreign_spec(id)?;
                let entry = CalledEntry::ExternC(id);
                if !self.called.contains(&entry) { self.called.push(entry); }
                self.type_of(id)?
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
        let routine = match by {
            Callee::Native(id) => self.part(id, 0)?,
            Callee::ExternC(id) => self.foreign_spec(id)?.0,
            Callee::Itself(_) => self.recursion.as_ref().unwrap().routine,
        };
        let labels = match &dest.to { To::Label(k) => vec![*k], To::Each(ks) => ks.to_vec(), To::Turn { .. } | To::Or { .. } => unreachable!() };
        if labels.len() != shape.ways.len() {
            return self.refuse(value, "the result has several return paths. Match the answer before using the updated arguments")
        }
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
        let pair = self.paired_choice(result)?;
        let answer = pair.map_or(result, |p| p.0);
        let to = match self.choice(answer)? {
            None => self.t.refl(left, r)?,
            Some((ty, ctors)) => {
                let base = self.t.level();
                let route = |me: &mut Self, v: Local| -> Result<(Local, Local)> {
                    let v = if let Some((a, b)) = pair {
                        let n = me.t.level() - base;
                        let (a, b, p) = (me.t.shift(a, n)?, me.t.shift(b, n)?, me.t.shift(value, n)?);
                        let state = me.t.call("Pair::snd", &[a, b, p])?;
                        me.t.call("Pair::mk", &[a, b, v, state])?
                    } else { v };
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
                let on = if let Some((a, b)) = pair { self.t.call("Pair::fst", &[a, b, value])? } else { value };
                self.t.apply(to, &[on])?
            }
        };
        // Why it returns that.
        let small = self.small_all(&shape.us, &values)?;
        self.t.ctx.push(small);
        let does = match by {
            Callee::Native(id) => self.does_native(id, &shape, &terms, &values, given, x)?,
            Callee::ExternC(id) => self.does_extern_c(id, returns.ways, given, x)?,
            Callee::Itself(less) => self.does_again(&less, &terms)?,
        };
        let does = self.t.leave(does)?;
        let is = self.t.has_all(ts, env, &at, &values)?;
        let code = self.t.call("Code::call", &[dest.ways, ts, routine, places, routes])?;
        let proof = self.call_read("read_call", &[], &[p, dest.ways, ts, routine, places, routes, env, given, x, r, is, does, to])?;
        self.done(code, proof, value, dest)
    }

    /// Project the conjunct for `target` out of `needs` in the current context.
    fn extract_need(&mut self, target: CalledEntry) -> Result<Local> {
        let mut needs = self.entry(self.alone_slots() - 1)?;
        let p = self.program()?;
        let fe = if self.foreign_mode { Some(self.foreign()?) } else { None };
        let index = self.called.iter().position(|&e| e == target).unwrap();
        for i in 0..=index {
            let one = self.need(self.called[i], fe, p)?;
            let later = self.needs_after_at(i + 1, fe, p)?;
            let part = if i == index { "Pair::fst" } else { "Pair::snd" };
            needs = self.t.call(part, &[one, later, needs])?;
        }
        Ok(needs)
    }

    /// What a function with native code returns, in a context that ends with
    /// what `small_all` says of the arguments.
    fn does_native(&mut self, native: u32, shape: &Shape, terms: &[Local], values: &[Local], given: Local, x: Local) -> Result<Local> {
        let (n, a, f, is_on) = self.native_of(native)?;
        let entry = if is_on { CalledEntry::NativeOn(native) } else { CalledEntry::Native(native) };
        let need_val = self.extract_need(entry)?;
        let p = self.program()?;
        let mut does = if is_on {
            let env = self.foreign_env()?;
            let fe = self.foreign()?;
            let has = self.t.call("LinkedCodeOn::found", &[a, f, n, fe, p, need_val])?;
            let more = self.t.call("LinkedCodeOn::needs", &[a, f, n, fe, p, need_val])?;
            let right = self.part(native, 5)?;
            self.t.apply(right, &[env, p, has, more])?
        } else {
            let has = self.t.call("LinkedCode::found", &[a, f, n, p, need_val])?;
            let more = self.t.call("LinkedCode::needs", &[a, f, n, p, need_val])?;
            let right = self.part(native, 4)?;
            self.t.apply(right, &[p, has, more])?
        };
        let s = self.t.var(0)?;
        let values1 = values.iter().map(|&v| self.t.shift(v, 1)).collect::<Result<Vec<_>>>()?;
        let mut from = 0;
        for (i, &arg) in terms.iter().enumerate() {
            let arg = self.t.shift(arg, 1)?;
            does = self.t.apply(does, &[arg])?;
            let n = shape.uses[i].len();
            if n == 0 { continue }
            let parts: Vec<_> = (0..n).map(|k| (s, from + k, shape.us.len())).collect();
            let fits = self.fits_from(&shape.us, &values1, from, n, &parts)?;
            does = self.t.apply(does, &[fits])?;
            from += n;
        }
        if !is_on && self.foreign_mode {
            let fe = self.foreign()?;
            let routine = self.part(native, 0)?;
            let given1 = self.t.shift(given, 1)?;
            let x1 = self.t.shift(x, 1)?;
            does = self.t.call("returns_in_foreign", &[fe, p, routine, given1, x1, does])?;
        }
        Ok(does)
    }

    /// What an `extern C fn` returns under `fe`, using `HasForeign` from `needs`.
    fn does_extern_c(&mut self, id: u32, ways: Local, given: Local, x: Local) -> Result<Local> {
        let need_val = self.extract_need(CalledEntry::ExternC(id))?;
        let (_, spec) = self.foreign_spec(id)?;
        let fe = self.foreign()?;
        let p = self.program()?;
        let given1 = self.t.shift(given, 1)?;
        let x1 = self.t.shift(x, 1)?;
        let left_ty = self.t.left(ways)?;
        let opt = self.t.known("Option")?;
        let opt = self.t.global_id(opt)?;
        let some = self.t.known("Some")?;
        let some = self.t.global_id(some)?;
        let opt_left = self.t.apply(opt, &[left_ty])?;
        let some_x = self.t.apply(some, &[left_ty, x1])?;
        let is_ = self.t.refl(opt_left, some_x)?;
        self.t.call("has_foreign_returns", &[spec, fe, p, need_val, given1, x1, is_])
    }

    /// The same for the function that is being read.
    fn does_again(&mut self, less: &Src, terms: &[Local]) -> Result<Local> {
        let own = self.recursion.clone().unwrap();
        let again = self.again_slots();
        let args = terms.iter().map(|&x| self.t.shift(x, 1)).collect::<Result<Vec<_>>>()?;
        let mut m = own.measure.f;
        for i in 0..own.measure.level { let y = if i < again { Local::NAT } else { args[i - again] }; m = self.t.apply(m, &[y])?; }
        let m = self.t.el.a.beta(m)?;
        let m = self.t.copy(m)?;
        let (mine, k) = (self.t.at(own.measure)?, self.entry(self.bound_slot())?);
        let (less, now) = (self.t.term(less)?, self.entry(again + own.count)?);
        let below = self.t.call("descend", &[m, mine, k, less, now])?;
        let (smaller, s) = (self.entry(self.smaller_slot())?, self.t.var(0)?);
        let does = self.t.apply(smaller, &args)?;
        self.t.apply(does, &[below, s])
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
