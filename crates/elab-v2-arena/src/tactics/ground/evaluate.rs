//! Evaluation that keeps names. A call stays as written until its function is
//! listed, is a small case distinction, or can take a step on its argument.
use super::*;

/// How to write the recursive call in a function's body as a call again.
/// `subject` is the argument that recursion goes down on, `extra` are the
/// arguments that follow the recursor. The type of the subject has `index`.
#[derive(Clone)]
pub(super) struct Fold { subject: usize, extra: Vec<usize>, index: Option<usize> }

/// Definitions this small are read as their bodies.
const SMALL: usize = 90;
const WRAPPER: usize = 24;
const FEW: usize = 6;

impl Ground<'_, '_, '_> {
    /// The normal form of a term. Equal ones are the same up to conversion.
    pub(super) fn value(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.values.get(&x) { return Ok(y) }
        self.el.a.tick(self.d)?;
        let y = match self.el.a.get(x) {
            N::App(..) | N::Global(..) | N::Rec(..) | N::Fst(_) | N::Snd(_) | N::ElimNat(..) | N::J(..) => self.head(x)?,
            N::Zero => self.el.a.put(N::Lit(0))?,
            N::Succ(n) => {
                let n = self.value(n)?;
                match self.el.a.get(n) {
                    N::Lit(k) if k < u64::MAX => self.el.a.put(N::Lit(k + 1))?,
                    _ => self.el.a.put(N::Succ(n))?,
                }
            }
            N::Lam(a, b) => {
                let (a, b) = (self.value(a)?, self.value(b)?);
                match self.el.a.get(b) {
                    // `|x| f(x)` is `f`.
                    N::App(f, v) if self.el.a.get(v) == N::Var(0) && !self.el.a.depends_on(f, 0, 0)? => {
                        let anything = self.truth[0];
                        self.el.a.sub(f, anything)?
                    }
                    _ => self.el.a.put(N::Lam(a, b))?,
                }
            }
            node => {
                let node = node.map(|y, _| self.value(y))?;
                self.el.a.put(node)?
            }
        };
        self.values.insert(x, y);
        self.values.insert(y, y);
        Ok(y)
    }

    fn body(&mut self, id: u32, levels: u32) -> Result<Option<Local>> {
        if let Some(&body) = self.bodies.get(&(id, levels)) { return Ok(Some(body)) }
        self.el.module.request_body(id);
        let Some(&Some(body)) = self.el.module.definitions.get(id as usize) else { return Ok(None) };
        let body = self.el.a.import(self.el.module, body, levels, 0)?;
        let body = self.copy(body)?;
        self.bodies.insert((id, levels), body);
        Ok(Some(body))
    }

    fn applied(&mut self, mut f: Local, args: &[Local]) -> Result<Local> {
        for (i, &x) in args.iter().enumerate() {
            let N::Lam(_, body) = self.el.a.get(f) else { return self.el.a.apply(f, &args[i..]) };
            f = self.el.a.sub(body, x)?;
        }
        Ok(f)
    }

    fn head(&mut self, mut x: Local) -> Result<Local> {
        loop {
            self.el.a.tick(self.d)?;
            let (h, mut args) = self.el.a.head_args(x);
            if args.is_empty() && !matches!(h, N::Global(..) | N::Fst(_) | N::Snd(_) | N::ElimNat(..) | N::J(..)) {
                return if matches!(h, N::Rec(..)) { Ok(x) } else { self.value(x) };
            }
            match h {
                N::Lam(..) => {
                    let mut f = x;
                    for _ in &args { if let N::App(g, _) = self.el.a.get(f) { f = g } }
                    x = self.applied(f, &args)?;
                    continue;
                }
                N::Rec(id, _) => {
                    let Some((at, _)) = self.recursion(id) else { return Ok(x) };
                    if at >= args.len() { return Ok(x) }
                    args[at] = self.value(args[at])?;
                    if let Some(y) = self.fire(h, &args, at, None)? { x = y; continue }
                    for a in &mut args[at + 1..] { *a = self.value(*a)?; }
                }
                N::ElimNat(m, b, step, n) => {
                    let n = self.value(n)?;
                    if let Some(y) = self.count(m, b, step, n, None)? { x = self.el.a.apply(y, &args)?; continue }
                    for a in &mut args { *a = self.value(*a)?; }
                    let f = self.el.a.put(N::ElimNat(m, b, step, n))?;
                    return self.el.a.apply(f, &args);
                }
                N::Fst(p) | N::Snd(p) => {
                    let p = self.value(p)?;
                    let first = matches!(h, N::Fst(_));
                    if let N::Pair(_, a, b) = self.el.a.get(p) {
                        x = self.el.a.apply(if first { a } else { b }, &args)?;
                        continue;
                    }
                    for a in &mut args { *a = self.value(*a)?; }
                    let f = self.el.a.put(if first { N::Fst(p) } else { N::Snd(p) })?;
                    return self.el.a.apply(f, &args);
                }
                N::J(m, b, p) => {
                    let p = self.value(p)?;
                    if matches!(self.el.a.get(p), N::Refl(..)) { x = self.el.a.apply(b, &args)?; continue }
                    for a in &mut args { *a = self.value(*a)?; }
                    let f = self.el.a.put(N::J(m, b, p))?;
                    return self.el.a.apply(f, &args);
                }
                N::Global(..) if self.is_opaque(x) => return Ok(x),
                N::Global(id, levels) => {
                    for a in &mut args { *a = self.value(*a)?; }
                    if let Some(x) = self.packed(id, &args)? { return Ok(x) }
                    self.blocker = None;
                    if let Some(y) = self.step(id, levels, &args)? { x = y; continue }
                    if let Some(on) = self.blocker.take() {
                        let h = self.el.a.put(h)?;
                        let y = self.el.a.apply(h, &args)?;
                        self.blocked.insert(y, on);
                        return Ok(y);
                    }
                }
                _ => for a in &mut args { *a = self.value(*a)?; },
            }
            let h = self.el.a.put(h)?;
            return self.el.a.apply(h, &args);
        }
    }

    /// `x`, for a record that is made of the fields of `x`.
    fn packed(&mut self, ctor: u32, args: &[Local]) -> Result<Option<Local>> {
        let Some(id) = ctor.checked_sub(1) else { return Ok(None) };
        let Some(f) = self.el.module.families.get(&id).filter(|f| f.eta && f.nth(0) == ctor) else { return Ok(None) };
        let (params, (count, _)) = (f.params.len(), f.contents(0));
        if count == 0 || args.len() != params + count { return Ok(None) }
        let mut whole = None;
        for (i, &a) in args[params..].iter().enumerate() {
            let (N::Global(g, _), xs) = self.el.a.head_args(a) else { return Ok(None) };
            if g != id + 2 + i as u32 || xs.len() != params + 1 || whole.is_some_and(|w| w != xs[params]) { return Ok(None) }
            whole = Some(xs[params]);
        }
        Ok(whole)
    }

    /// One step of a call whose arguments are in normal form.
    fn step(&mut self, id: u32, levels: u32, args: &[Local]) -> Result<Option<Local>> {
        if let Some(&k) = self.known.get(&id) {
            match k {
                Known::Add if args.len() == 2 => {
                    if let Some(y) = self.computed(id, levels, args)? { return Ok(Some(y)) }
                    return self.body(id, levels)?.map(|f| self.applied(f, args)).transpose();
                }
                Known::Beq if args.len() == 4 => return self.compared(args),
                Known::Le | Known::Lt => return Ok(None),
                Known::Number if args.len() == 2 && matches!(self.el.a.head_args(args[1]).0, N::Global(c, _) if self.el.module.built_by(c).is_some()) => {}
                Known::Number | Known::Word => {
                    for &a in args { if self.is_open(a)? || !self.el.a.is_closed(a) { return Ok(None) } }
                }
                // The function behind `==` on numbers.
                Known::Same if args.len() == 2 => {
                    if let Some(y) = self.computed(id, levels, args)? { return Ok(Some(y)) }
                    let nat = self.el.a.put(N::Nat)?;
                    if self.number_test.is_none() { self.number_test = Some(self.test_for(nat)?); }
                    let Some(test) = self.number_test.flatten() else { return Ok(None) };
                    return self.beq(nat, test, args[0], args[1]).map(Some);
                }
                Known::Plus | Known::Product | Known::Times | Known::Arithmetic | Known::Same | Known::Over | Known::Rest | Known::Minus | Known::AtMost =>
                    return self.computed(id, levels, args),
                _ => {}
            }
        }
        if let Some(y) = self.projected(id, args)? { return Ok(Some(y)) }
        // A rule wants to see this call.
        if self.kept.contains(&id) && !self.listed.contains(&id) {
            for &a in args { if self.is_open(a)? || !self.el.a.is_closed(a) { return Ok(None) } }
        }
        // A recursive function takes a step on its argument or stays a call.
        let recursive = self.listed.contains(&id) && self.fold(id, levels, args.len())?.is_some();
        if !recursive && self.listed.contains(&id) || self.is_small(id)? {
            let Some(body) = self.body(id, levels)? else { return Ok(None) };
            return self.applied(body, args).map(Some);
        }
        self.progress(id, levels, args, 0)
    }

    /// Arithmetic on literals.
    fn computed(&mut self, id: u32, levels: u32, args: &[Local]) -> Result<Option<Local>> {
        if args.is_empty() || !args.iter().all(|&a| matches!(self.el.a.get(a), N::Lit(_) | N::Big(_))) { return Ok(None) }
        let f = self.el.a.put(N::Global(id, levels))?;
        let x = self.el.a.apply(f, args)?;
        self.evaluated(x).map(Some)
    }

    fn evaluated(&mut self, x: Local) -> Result<Local> {
        let y = self.el.a.whnf(self.el.module, x, self.d)?;
        let y = self.copy(y)?;
        Ok(match self.el.a.get(y) {
            N::Zero => self.el.a.put(N::Lit(0))?,
            N::Succ(n) => {
                let n = self.evaluated(n)?;
                let n = self.el.a.put(N::Succ(n))?;
                self.value(n)?
            }
            _ => y,
        })
    }

    /// A field of a known record. Dictionaries are always known.
    fn projected(&mut self, id: u32, args: &[Local]) -> Result<Option<Local>> {
        let Some(&(family, _)) = self.el.module.observations.get(&id) else { return Ok(None) };
        let f = &self.el.module.families[&family];
        if !f.eta { return Ok(None) }
        let (class, params) = (f.class, f.params.len());
        let Some(&target) = args.get(params) else { return Ok(None) };
        // Under the binder of a type, nothing tells its universe.
        if class && args.len() == params + 3 && self.el.a.is_closed(args[0])
            && let Some((&beq, _)) = self.known.iter().find(|(_, k)| **k == Known::Beq)
            && self.is_test(beq, id)?
        {
            let f = self.global_for(beq, args[0])?;
            return self.el.a.apply(f, args).map(Some);
        }
        let mut target = target;
        if class {
            target = self.el.a.whnf(self.el.module, target, self.d)?;
            target = self.copy(target)?;
        }
        let (N::Global(mut ctor, levels), mut parts) = self.el.a.head_args(target) else { return Ok(None) };
        if ctor != family + 1 {
            // A call that makes a record, if the field then has a value.
            if self.opening || self.known.contains_key(&ctor) { return Ok(None) }
            let Some(body) = self.body(ctor, levels)? else { return Ok(None) };
            let made = self.applied(body, &parts)?;
            let N::Global(c, _) = self.el.a.head_args(made).0 else { return Ok(None) };
            if c != family + 1 { return Ok(None) }
            (ctor, parts) = (c, self.el.a.head_args(made).1);
            let at = params + (id - family - 2) as usize;
            let Some(&field) = parts.get(at) else { return Ok(None) };
            let field = self.value(field)?;
            if self.is_stuck(field)? { return Ok(None) }
            parts[at] = field;
        }
        debug_assert_eq!(ctor, family + 1);
        let Some(&value) = parts.get(params + (id - family - 2) as usize) else { return Ok(None) };
        self.el.a.apply(value, &args[params + 1..]).map(Some)
    }

    /// Whether a match or a stuck call is what is left of `x`.
    fn is_stuck(&mut self, x: Local) -> Result<bool> {
        if self.blocked.contains_key(&x) { return Ok(true) }
        Ok(matches!(self.el.a.head_args(x).0, N::Rec(..) | N::ElimNat(..) | N::J(..)))
    }

    /// Whether `beq(x, y)` is the method `id`.
    fn is_test(&mut self, beq: u32, id: u32) -> Result<bool> {
        let levels = self.lowest(beq)?;
        let Some(mut body) = self.body(beq, levels)? else { return Ok(false) };
        while let N::Lam(_, inner) = self.el.a.get(body) { body = inner }
        Ok(matches!(self.el.a.head_args(body).0, N::Global(i, _) if i == id))
    }

    /// `beq(a, b)` for two values. The test is left alone if either is unknown.
    fn compared(&mut self, args: &[Local]) -> Result<Option<Local>> {
        let &[ty, test, a, b] = args else { return Ok(None) };
        if a == b && !self.is_open(a)? && self.el.a.is_closed(a) { return Ok(Some(self.truth[1])) }
        let (ha, hb) = (self.el.a.head_args(a).0, self.el.a.head_args(b).0);
        let literal = |n| matches!(n, N::Lit(_) | N::Big(_));
        if literal(ha) && literal(hb) { return Ok(Some(self.truth[usize::from(ha == hb)])) }
        let built = |g: &Self, n| matches!(n, N::Global(id, _) if g.el.module.built_by(id).is_some());
        let word = matches!(self.el.a.head_args(ty).0, N::Global(id, _) if self.el.module.known("BitVec") == Some(id));
        let beq = *self.known.iter().find(|(_, k)| **k == Known::Beq).unwrap().0;
        // A test that nothing vouches for is just a function.
        let known = matches!(self.el.a.get(ty), N::Nat) || self.law(ty, test)?.is_some();
        if word || known && self.el.a.is_closed(ty) && (!built(self, ha) || !built(self, hb)) {
            if self.is_open(a)? || self.is_open(b)? || !self.el.a.is_closed(a) || !self.el.a.is_closed(b)
                || !word && matches!(self.el.a.get(ty), N::Nat) { return Ok(None) }
            let f = self.global_for(beq, ty)?;
            let x = self.el.a.apply(f, args)?;
            let y = self.evaluated(x)?;
            return Ok((y == self.truth[0] || y == self.truth[1]).then_some(y));
        }
        // The dictionary's own function, one level deep.
        let dictionary = self.el.a.whnf(self.el.module, test, self.d)?;
        let dictionary = self.copy(dictionary)?;
        let (N::Global(made, _), parts) = self.el.a.head_args(dictionary) else { return Ok(None) };
        if self.el.module.built_by(made).is_none() { return Ok(None) }
        let Some(&f) = parts.last() else { return Ok(None) };
        let mut x = self.applied(f, &[a, b])?;
        if let (N::Global(id, levels), args) = self.el.a.head_args(x) && !self.known.contains_key(&id) && let Some(body) = self.body(id, levels)? {
            x = self.applied(body, &args)?;
        }
        Ok(Some(x))
    }

    /// The position of the scrutinee, and the family, of a plain recursor.
    pub(super) fn recursion(&self, rec: u32) -> Option<(usize, u32)> {
        let id = *self.el.module.recursors.get(&rec)?;
        self.el.module.scrutinee(id).map(|at| (at, id))
    }

    /// The step of a recursor on a constructor. `call` writes its recursive
    /// calls as calls.
    fn fire(&mut self, h: N, args: &[Local], at: usize, call: Option<(u32, u32, &Fold, &[Local])>) -> Result<Option<Local>> {
        let N::Rec(id, levels) = h else { return Ok(None) };
        let mut args = args.to_vec();
        // The scrutinee is a value already, so evaluating a stuck one again
        // would only repeat work. A record is as good as its fields.
        if let Some(&family) = self.el.module.recursors.get(&id) && !self.el.module.families[&family].eta {
            let head = self.el.a.head_args(args[at]).0;
            let made = matches!(head, N::Global(c, _) if self.el.module.families[&family].has_constructor(c));
            if !made {
                // A constant can name a known value.
                let constant = matches!(head, N::Global(..)) && self.el.a.is_closed(args[at]) && !self.is_open(args[at])?;
                args[at] = if constant {
                    let value = self.el.a.whnf(self.el.module, args[at], self.d)?;
                    self.copy(value)?
                } else if let Some(value) = self.maker(args[at])? { self.value(value)? } else { return Ok(None) };
            }
        }
        let args = &args[..];
        let mut stack: Vec<_> = args.iter().rev().copied().collect();
        let Some(mut x) = self.el.a.iota(self.el.module, id, levels, &mut stack, self.d)? else { return Ok(None) };
        if let Some((id, levels, fold, all)) = call {
            let family = self.el.module.recursors[&match h { N::Rec(id, _) => id, _ => unreachable!() }];
            let target = self.el.a.head_args(args[at]).0;
            let N::Global(ctor, _) = target else { return Ok(None) };
            let children = self.el.module.families[&family].simple_children(ctor);
            // The last arguments of a minor are the results at the children.
            let mut spine = vec![];
            for _ in 0..children.len() {
                let N::App(f, ih) = self.el.a.get(x) else { return Ok(None) };
                spine.push(ih);
                x = f;
            }
            for ih in spine.into_iter().rev() {
                let ih = match self.el.a.get(ih) {
                    N::App(_, part) if children.iter().all(|c| *c) => self.recalled(id, levels, fold, all, part)?.unwrap_or(ih),
                    _ => ih,
                };
                x = self.el.a.put(N::App(x, ih))?;
            }
        }
        while let Some(a) = stack.pop() { x = self.el.a.put(N::App(x, a))? }
        Ok(Some(x))
    }

    /// The constructor that a call comes to without looking at its arguments.
    fn maker(&mut self, mut x: Local) -> Result<Option<Local>> {
        for _ in 0..8 {
            let (N::Global(id, levels), args) = self.el.a.head_args(x) else { return Ok(None) };
            if self.el.module.built_by(id).is_some() { return Ok(Some(x)) }
            if self.known.contains_key(&id) || self.kept.contains(&id) { return Ok(None) }
            let Some(body) = self.body(id, levels)? else { return Ok(None) };
            x = self.applied(body, &args)?;
        }
        Ok(None)
    }

    fn count(&mut self, m: Local, base: Local, step: Local, n: Local, call: Option<(u32, u32, &Fold, &[Local])>) -> Result<Option<Local>> {
        let less = match self.el.a.get(n) {
            N::Zero | N::Lit(0) => return Ok(Some(base)),
            N::Succ(p) => p,
            node @ (N::Lit(_) | N::Big(_)) => self.el.a.pred(node)?,
            _ => return Ok(None),
        };
        let ih = match call {
            Some((id, levels, fold, all)) => self.recalled(id, levels, fold, all, less)?,
            None => None,
        };
        let ih = match ih { Some(x) => x, None => self.el.a.put(N::ElimNat(m, base, step, less))? };
        self.el.a.apply(step, &[less, ih]).map(Some)
    }

    /// The function `id` at `part`, as a function of what follows the recursor.
    fn recalled(&mut self, id: u32, levels: u32, fold: &Fold, all: &[Local], part: Local) -> Result<Option<Local>> {
        let mut args = all.to_vec();
        args[fold.subject] = part;
        if let Some(i) = fold.index {
            let Some(ty) = self.type_of(part)? else { return Ok(None) };
            let Some(&index) = self.el.a.head_args(ty).1.last() else { return Ok(None) };
            args[i] = index;
        }
        if !fold.extra.is_empty() {
            let mut places = vec![];
            for &i in &fold.extra {
                let ty = self.el.a.fields(self.el.module, id, levels, &all[..i])?;
                let N::Pi(ty, _) = self.el.a.get(ty) else { return Ok(None) };
                let ty = self.copy(ty)?;
                // Two arguments of one type need two places.
                let x = self.variable(ty)?;
                places.push((x, ty));
                args[i] = x;
            }
            let f = self.el.a.put(N::Global(id, levels))?;
            let call = self.el.a.apply(f, &args)?;
            return self.binding(&places, call).map(Some);
        }
        let f = self.el.a.put(N::Global(id, levels))?;
        self.el.a.apply(f, &args).map(Some)
    }

    /// Unfold a call if that lets a match on an argument take a step.
    pub(super) fn progress(&mut self, id: u32, levels: u32, args: &[Local], depth: usize) -> Result<Option<Local>> {
        if depth > 8 || self.known.get(&id).is_some_and(|k| !matches!(k, Known::And | Known::Or | Known::Not | Known::Number | Known::Word)) { return Ok(None) }
        let Some(body) = self.body(id, levels)? else { return Ok(None) };
        let mut x = self.applied(body, args)?;
        loop {
            self.el.a.tick(self.d)?;
            let (h, mut inner) = self.el.a.head_args(x);
            match h {
                N::Lam(..) if !inner.is_empty() => {
                    let mut f = x;
                    for _ in &inner { if let N::App(g, _) = self.el.a.get(f) { f = g } }
                    x = self.applied(f, &inner)?;
                }
                N::Rec(rec, _) => {
                    let Some((at, _)) = self.recursion(rec) else { return Ok(None) };
                    if at >= inner.len() { return Ok(None) }
                    inner[at] = self.value(inner[at])?;
                    let fold = self.fold(id, levels, args.len())?;
                    let y = self.fire(h, &inner, at, fold.as_ref().map(|f| (id, levels, f, args)))?;
                    if y.is_none() && self.opening {
                        let h = self.el.a.put(h)?;
                        return self.el.a.apply(h, &inner).map(Some);
                    }
                    self.blocker = if y.is_none() { Some(inner[at]) } else { None };
                    return Ok(y);
                }
                N::ElimNat(m, b, step, n) => {
                    let n = self.value(n)?;
                    let fold = self.fold(id, levels, args.len())?;
                    let Some(y) = self.count(m, b, step, n, fold.as_ref().map(|f| (id, levels, f, args)))? else {
                        if self.opening {
                            let f = self.el.a.put(N::ElimNat(m, b, step, n))?;
                            return self.el.a.apply(f, &inner).map(Some);
                        }
                        self.blocker = Some(n);
                        return Ok(None);
                    };
                    return self.el.a.apply(y, &inner).map(Some);
                }
                N::Global(next, ls) => {
                    for a in &mut inner { *a = self.value(*a)?; }
                    if let Some(y) = self.projected(next, &inner)? { x = y; continue }
                    if self.listed.contains(&next) && let Some(body) = self.body(next, ls)? { x = self.applied(body, &inner)?; continue }
                    return self.progress(next, ls, &inner, depth + 1);
                }
                _ => return Ok(None),
            }
        }
    }

    /// A stuck call as its body, stopped at the match that it waits for.
    pub(super) fn opened(&mut self, x: Local) -> Result<Option<Local>> {
        let (N::Global(id, levels), args) = self.el.a.head_args(x) else { return Ok(None) };
        self.opening = true;
        let y = self.progress(id, levels, &args, 0);
        self.opening = false;
        y
    }

    /// Whether the body of `id` is a recursor applied to parameters.
    fn fold(&mut self, id: u32, levels: u32, count: usize) -> Result<Option<Fold>> {
        if let Some(f) = self.folds.get(&id) { return Ok(f.clone().filter(|_| count >= 1)) }
        let fold = self.find_fold(id, levels)?;
        self.folds.insert(id, fold.clone());
        Ok(fold)
    }

    fn find_fold(&mut self, id: u32, levels: u32) -> Result<Option<Fold>> {
        let Some(mut body) = self.body(id, levels)? else { return Ok(None) };
        let mut n = 0u32;
        while let N::Lam(_, inner) = self.el.a.get(body) { body = inner; n += 1 }
        // Parameters are the bound variables here.
        let parameter = |g: &Self, x| match g.el.a.get(x) { N::Var(i) if i < n => Some((n - 1 - i) as usize), _ => None };
        let (h, args) = self.el.a.head_args(body);
        let mut indexed = false;
        let (subject, mut prefix, extra) = match h {
            N::Rec(rec, _) => {
                let Some((at, family)) = self.recursion(rec) else { return Ok(None) };
                if at >= args.len() { return Ok(None) }
                indexed = self.el.module.families[&family].has_index();
                (args[at], args[..at].to_vec(), args[at + 1..].to_vec())
            }
            N::ElimNat(m, b, s, x) => (x, vec![m, b, s], args),
            _ => return Ok(None),
        };
        let Some(subject) = parameter(self, subject) else { return Ok(None) };
        let Some(extra) = extra.iter().map(|&x| parameter(self, x)).collect::<Option<Vec<_>>>() else { return Ok(None) };
        if extra.iter().enumerate().any(|(i, x)| *x == subject || extra[..i].contains(x)) { return Ok(None) }
        let index = match if indexed { prefix.pop() } else { None } {
            Some(x) => match parameter(self, x) { Some(i) if i != subject && !extra.contains(&i) => Some(i), _ => return Ok(None) },
            None => None,
        };
        for &i in extra.iter().chain([&subject]).chain(&index) {
            for &x in &prefix { if self.el.a.depends_on(x, n - 1 - i as u32, 0)? { return Ok(None) } }
        }
        Ok(Some(Fold { subject, extra, index }))
    }

    fn is_wrapper(&self, x: Local) -> bool {
        let (mut todo, mut n) = (vec![x], 0);
        while let Some(x) = todo.pop() {
            let node = self.el.a.get(x);
            n += 1;
            if n >= WRAPPER || matches!(node, N::Rec(..) | N::ElimNat(..) | N::ElimEmpty(..) | N::J(..)) { return false }
            todo.extend(node.children());
        }
        true
    }

    /// A function that only distinguishes a few cases of a parameter, or
    /// that is a short name for something else.
    fn is_small(&mut self, id: u32) -> Result<bool> {
        if let Some(&b) = self.small.get(&id) { return Ok(b) }
        let levels = self.lowest(id)?;
        let small = !self.known.contains_key(&id) && match self.body(id, levels)? {
            Some(mut body) => {
                let mut params = 0;
                while let N::Lam(_, inner) = self.el.a.get(body) { body = inner; params += 1 }
                let (h, args) = self.el.a.head_args(body);
                match h {
                    N::Rec(rec, _) if params > 0 => match self.recursion(rec) {
                        Some((at, family)) if at < args.len() => {
                            let f = &self.el.module.families[&family];
                            f.is_flat() && f.count() <= FEW && self.tree(body, SMALL) < SMALL
                        }
                        _ => false,
                    },
                    // Another way to write a call or two.
                    _ => params > 0 && self.is_wrapper(body),
                }
            }
            _ => false,
        };
        self.small.insert(id, small);
        Ok(small)
    }

    fn tree(&self, x: Local, most: usize) -> usize {
        let (mut todo, mut n) = (vec![x], 0);
        while let Some(x) = todo.pop() {
            n += 1;
            if n >= most { break }
            todo.extend(self.el.a.get(x).children());
        }
        n
    }

    /// The same for what an implication assumes and says. A claim about all
    /// values of some type stays as written, so that it fits other claims.
    pub(super) fn exposed_within(&mut self, x: Local) -> Result<Local> {
        let x = self.exposed(x)?;
        let N::Pi(a, b) = self.el.a.get(x) else { return Ok(x) };
        if !self.claims(a)? { return Ok(x) }
        let (c, d) = (self.exposed_within(a)?, self.exposed_within(b)?);
        if (a, b) == (c, d) { Ok(x) } else { self.el.a.put(N::Pi(c, d)) }
    }

    /// Look at a proposition: unfold names until a connective shows.
    pub(super) fn exposed(&mut self, x: Local) -> Result<Local> {
        let sealed: Vec<u32> = self.known.iter().filter(|(_, k)| matches!(k, Known::Le | Known::Lt)).map(|(id, _)| *id).collect();
        let y = self.el.a.expose(self.el.module, x, &|id| sealed.contains(&id), self.d)?;
        self.copy(y)
    }
}
