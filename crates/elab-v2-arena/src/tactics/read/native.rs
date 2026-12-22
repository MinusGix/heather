//! Whole functions: how they are called, their proof, and calls of others.
use super::*;

/// A function type, taken apart: its parameters, each over the ones before,
/// the result over all of them, and how the function is called.
struct Shape { params: Vec<Local>, uses: Vec<Vec<Ty>>, result: Local, ways: Vec<Vec<Ty>>, us: Vec<Ty>, choice: bool }

impl Reader<'_, '_, '_> {
    /// Take a function type apart. Enters its parameters.
    fn shape(&mut self, ty: Local) -> Result<Shape> {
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

    /// How a result leaves a function, and with which label for each constructor.
    fn results(&mut self, shape: &Shape) -> Result<Dest> {
        if !shape.choice {
            let (_, put) = self.put_all(shape.result)?;
            return self.dest(shape.ways.clone(), To::Label(0), shape.result, put)
        }
        let (ty, ctors) = self.choice(shape.result)?.unwrap();
        let ways = self.t.ways(shape.ways.iter())?;
        let left = self.t.left(ways)?;
        let out = self.by_choice(ty, left, &ctors, |me, k, fields| {
            let xs = me.handed(&ctors[k].1, fields, fields.len())?;
            let xs = me.t.tuple(&ctors[k].2, &xs)?;
            me.leaving(&shape.ways, k, xs)
        })?;
        self.t.ctx.push(ty);
        let (out, x) = (self.t.shift(out, 1)?, self.t.var(0)?);
        let out = self.t.apply(out, &[x])?;
        let out = self.t.leave(out)?;
        self.dest_of(shape.ways.clone(), To::Each((0..ctors.len()).collect::<Vec<_>>().into()), out)
    }

    /// Native code for `f`, as a term of type `Native(f)`.
    pub(super) fn function(&mut self, goal: Local) -> Result<Local> {
        let goal = self.t.whnf(goal)?;
        let native = self.t.id("NativeCode");
        let (N::Global(id, _), args) = self.t.el.a.head_args(goal) else { return Err(err("`read` proves `Native(f)` for a function `f`")) };
        if id != native { return Err(err("`read` proves `Native(f)` for a function `f`")) }
        if !self.t.el.a.is_closed(goal) { return Err(err("`read` needs a function that doesn't depend on anything local")) }
        let (a, f) = (self.t.copy(args[0])?, self.t.copy(args[1])?);
        if let N::Global(id, _) = self.t.el.a.get(f) { self.natives.remove(&id); }
        // The context of all that follows: a program, what the calls need of
        // it, and the parameters.
        let program = self.t.global("Program")?;
        self.t.ctx.push(program);
        let needs = self.needs()?;
        self.t.ctx.push(needs);
        let shape = self.shape(a)?;
        let mut scope = self.t.empty_scope()?;
        let count = shape.params.len();
        let mut values = vec![];
        for i in 0..count {
            let x = self.t.var(count - 1 - i)?;
            let ty = self.t.shift(shape.params[i], count - i)?;
            let mut at = vec![];
            for (x, t) in self.parts(ty, x)? {
                at.push((scope.size, t));
                scope = self.grow(&scope, t, x)?;
                values.push(x);
            }
            if !at.is_empty() { self.hold(x, ty, &at)?; }
        }
        let dest = self.results(&shape)?;
        let mut e = self.t.exp(f);
        for i in 0..count { let x = self.t.var(count - 1 - i)?; e.args.push(self.t.src(x)); }
        let read = self.tail(e, shape.result, scope, &dest)?;

        // The routine. Its name only has to differ from those of others.
        let name = match self.t.el.a.get(f) { N::Global(id, _) => self.t.el.module.global_name(id), _ => self.t.show(f) };
        let digest = crate::sha::digest(name.as_bytes());
        let name = self.t.put(N::Lit(u64::from_be_bytes(digest[..8].try_into().unwrap())))?;
        let us = self.t.tys(&shape.us)?;
        let routine = self.t.call("MkRoutine", &[name, us, dest.ways])?;
        // Its proof, for the arguments in the context.
        let ty = self.t.global("Ty")?;
        let start = self.t.call("Table::of_list", &[ty, us])?;
        let code_ty = self.t.el.module.built_by(self.t.id("Code::jump")).unwrap();
        let code_ty = self.t.global_id(code_ty)?;
        let code_ty = self.t.apply(code_ty, &[dest.ways, start])?;
        let ctx = self.t.ctx.clone();
        let found = self.found(routine, code_ty, read.code, 0)?;
        // λ p found needs x1 s1 …
        self.t.ctx = vec![program, found];
        let mut vars = vec![0];
        let shifted = self.over(needs, &vars)?;
        self.t.ctx.push(shifted);
        vars.push(2);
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
        let values = values.into_iter().map(|x| self.over_from(x, ctx.len(), &vars)).collect::<Result<Vec<_>>>()?;
        let mut fits = vec![];
        for (at, n) in smalls {
            let s = self.t.var(self.t.level() - 1 - at)?;
            fits.extend((0..n).map(|i| (s, i, n)));
        }
        let small = self.fits(&shape.us, &values, &fits)?;
        let at = |me: &mut Self, v: Fun| -> Result<Local> {
            let mut x = v.f;
            for &j in &vars[..v.level] { let y = me.t.var(me.t.level() - 1 - j)?; x = me.t.apply(x, &[y])?; }
            Ok(x)
        };
        let (p, found) = (self.program()?, self.t.var(self.t.level() - 2)?);
        let (v, x, h) = (self.t.tuple(&shape.us, &values)?, at(self, read.left)?, at(self, read.proof)?);
        let mut right = self.t.call("native_right", &[p, routine, read.code, found, v, x, small, h])?;
        while self.t.level() > 0 { right = self.t.leave(right)?; }
        let needs = self.t.lam(program, needs)?;
        let how = self.passing(a, &shape, &dest)?;
        self.t.call("MkNativeCode", &[a, f, routine, how, read.code, needs, right])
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

    fn small(&mut self, u: Ty, x: Local) -> Result<Local> { let u = self.t.ty(u)?; self.t.call("small", &[u, x]) }

    fn small_all(&mut self, us: &[Ty], xs: &[Local]) -> Result<Local> {
        let (list, values) = (self.t.tys(us)?, self.t.tuple(us, xs)?);
        self.t.call("small_all", &[list, values])
    }

    /// The proof of `small_all(us)(xs)`, from where that of each part is.
    fn fits(&mut self, us: &[Ty], xs: &[Local], parts: &[(Local, usize, usize)]) -> Result<Local> {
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
            out = self.t.call("MkPair", &[a, b, s, out])?;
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
            // `dest.out` is over the program and what it needs as well.
            let mut x = dest.out.f;
            for i in 0..dest.out.level {
                let y = if i < 2 { Local::NAT } else { self.t.var(level + 1 - i)? };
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
            let (has, more) = self.need(id, 0)?;
            let one = self.t.call("Pair", &[has, more])?;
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
        let proj = self.t.global_id(self.t.id("NativeCode") + 2 + k)?;
        self.t.apply(proj, &[a, f, n])
    }

    fn need(&mut self, id: u32, by: usize) -> Result<(Local, Local)> {
        let (routine, code, needs) = (self.part(id, 0)?, self.part(id, 2)?, self.part(id, 3)?);
        let code_ty = {
            let ty = self.t.global("Ty")?;
            let (params, ways) = (self.t.call("Routine::params", &[routine])?, self.t.call("Routine::ways", &[routine])?);
            let start = self.t.call("Table::of_list", &[ty, params])?;
            let code_ty = self.t.el.module.built_by(self.t.id("Code::jump")).unwrap();
            let code_ty = self.t.global_id(code_ty)?;
            self.t.apply(code_ty, &[ways, start])?
        };
        let has = self.found(routine, code_ty, code, by)?;
        let p = self.t.var(by)?;
        Ok((has, self.t.apply(needs, &[p])?))
    }

    /// Call a function that has native code. All that the proof uses of it is
    /// what it returns.
    pub(super) fn call(&mut self, f: Local, native: u32, args: Vec<Src>, line: &mut Line, dest: &Dest) -> Result<Read> {
        let index = self.called.iter().position(|&i| i == native).unwrap_or_else(|| { self.called.push(native); self.called.len() - 1 });
        let (_, a, _) = self.native_of(native)?;
        let ctx = self.t.ctx.clone();
        self.t.ctx.clear();
        let shape = self.shape(a)?;
        self.t.ctx = ctx;
        if args.len() != shape.params.len() { let x = self.view_term(&View::Call { f, native, args })?; return self.refuse(x, "this function is given too few or too many arguments") }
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
        let (p, ts, env) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?);
        let routine = self.part(native, 0)?;
        let labels = match &dest.to { To::Label(k) => vec![*k], To::Each(ks) => ks.to_vec(), To::Turn { .. } => unreachable!() };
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
        let level = self.t.level();
        let mut needs = self.t.var(level - 2)?;
        let mut entry = None;
        for i in 0..=index {
            let (has, more) = self.need(self.called[i], level - 1)?;
            let one = self.t.call("Pair", &[has, more])?;
            let later = self.needs_after(i + 1, level - 1)?;
            if i == index {
                let one_ = self.t.call("Pair::fst", &[one, later, needs])?;
                entry = Some((self.t.call("Pair::fst", &[has, more, one_])?, self.t.call("Pair::snd", &[has, more, one_])?));
            } else { needs = self.t.call("Pair::snd", &[one, later, needs])?; }
        }
        let (has, more) = entry.unwrap();
        let p1 = self.t.var(level - 1)?;
        let right = self.part(native, 4)?;
        let mut does = self.t.apply(right, &[p1, has, more])?;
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
        let does = self.t.leave(does)?;
        let is = self.t.has_all(ts, env, &at, &values)?;
        let code = self.t.call("Code::call", &[dest.ways, ts, routine, places, routes])?;
        let proof = self.t.call("read_call", &[p, dest.ways, ts, routine, places, routes, env, given, x, r, is, does, to])?;
        self.done(code, proof, value, dest)
    }

    fn needs_after(&mut self, from: usize, by: usize) -> Result<Local> {
        let mut out = self.t.put(N::Unit(0))?;
        for id in self.called[from..].to_vec().into_iter().rev() {
            let (has, more) = self.need(id, by)?;
            let one = self.t.call("Pair", &[has, more])?;
            out = self.t.call("Pair", &[one, out])?;
        }
        Ok(out)
    }

    /// `small_all` for some of the values, out of that for all of them.
    fn fits_from(&mut self, us: &[Ty], xs: &[Local], from: usize, n: usize, parts: &[(Local, usize, usize)]) -> Result<Local> {
        let mut out = self.t.put(N::Triv(0))?;
        for i in (from..from + n).rev() {
            let mut s = parts[i - from].0;
            for j in 0..=i {
                let (a, b) = (self.small(us[j], xs[j])?, self.small_all(&us[j + 1..], &xs[j + 1..])?);
                s = self.t.call(if j == i { "Pair::fst" } else { "Pair::snd" }, &[a, b, s])?;
            }
            let (a, b) = (self.small(us[i], xs[i])?, self.small_all(&us[i + 1..from + n], &xs[i + 1..from + n])?);
            out = self.t.call("MkPair", &[a, b, s, out])?;
        }
        Ok(out)
    }

    /// A term over parameters, for these arguments.
    fn over_terms(&mut self, x: Local, args: &[Local]) -> Result<Local> {
        let mut env = self.t.src(x);
        for &a in args { env = self.t.bind(&env, x, a); }
        self.t.term(&env)
    }
}
