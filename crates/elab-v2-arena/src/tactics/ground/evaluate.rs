//! Evaluation that keeps names. A call stays as written until its function is
//! listed, is a small case distinction, or can take a step on its argument.
use super::*;
use std::rc::Rc;

/// How to write the recursive call in a function's body as a call again.
/// `subject` is the argument that recursion goes down on, `extra` are the
/// arguments that follow the recursor. The type of the subject has `index`.
/// The function has so many `params`. A call can have more arguments, if it
/// gives a function.
#[derive(Clone)]
pub(super) struct Fold { subject: usize, extra: Vec<usize>, index: Option<usize>, params: usize }

/// What a function's body starts with, below its parameters.
#[derive(Clone)]
pub(super) enum Start {
    Match(Rc<Frame>),
    /// Something that no argument can make take a step, such as a constructor.
    Inert,
    Other,
}

/// The body of a function that is a match, in parts. Most calls are stuck on
/// what is matched, and the rest of the body can be large.
pub(super) struct Frame {
    params: usize,
    head: N,
    /// The arguments of the recursor, and which one is matched.
    parts: Vec<Local>,
    at: usize,
}

/// What a call does whose function has a [Frame].
enum Entered {
    /// The match waits for this.
    Stuck(Local),
    Stepped(Local),
    Never,
    /// Only the whole body tells.
    Unknown,
}

/// Definitions this small are read as their bodies.
const SMALL: usize = 90;
const WRAPPER: usize = 24;
/// Evaluation needs less stack for a level than other nested calls do.
const LEVELS: usize = 12;
const FEW: usize = 6;

impl Ground<'_, '_, '_> {
    /// The normal form of a term. Equal ones are the same up to conversion.
    pub(super) fn value(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.values.get(&x) { return Ok(y) }
        self.el.a.tick(self.d)?;
        crate::ensure(self.inside < LEVELS * heather_k1::nesting::limit(), "depth")?;
        self.inside += 1;
        let y = self.normal(x);
        self.inside -= 1;
        let y = self.with_first_proofs(y?)?;
        self.values.insert(x, y);
        self.values.insert(y, y);
        Ok(y)
    }

    /// A call with the proofs in bars that it was seen with first, so that it
    /// has one normal form whatever proofs it got.
    fn with_first_proofs(&mut self, x: Local) -> Result<Local> {
        let N::App(f, p) = self.el.a.get(x) else { return Ok(x) };
        let g = self.with_first_proofs(f)?;
        let mut q = p;
        if self.el.a.is_closed(g) && self.el.a.call_takes_bars(self.el.module, g) {
            match self.first.get(&g) {
                Some(&first) => q = first,
                None => if let Some(everywhere) = self.is_known_here(p)? {
                    self.first.insert(g, p);
                    if !everywhere { self.passing.push(g); }
                }
            }
        }
        if (f, p) == (g, q) { Ok(x) } else { self.el.a.put(N::App(g, q)) }
    }

    /// Forget the proofs and branch-local cache entries that only existed in a branch.
    pub(super) fn leave_branch(&mut self, passing: usize, became: usize) {
        if self.passing.len() > passing {
            for g in self.passing.drain(passing..) { self.first.remove(&g); }
            self.values.clear();
            self.blocked.clear();
            self.forget_masks();
            self.atoms.clear();
        }
        for (x, prev) in self.became_log.drain(became..).rev() {
            match prev {
                Some(old) => { self.became.insert(x, old); }
                None => { self.became.remove(&x); }
            }
        }
        self.guarded.clear();
        self.typed_by.clear();
        self.fixed.clear();
    }

    /// Whether all variables in `x` are those of the context. None if one of
    /// them only stands for something, as the place in a motive.
    fn is_known_here(&mut self, x: Local) -> Result<Option<bool>> {
        if !self.el.a.is_closed(x) { return Ok(None) }
        let (mut todo, mut seen, mut everywhere) = (vec![x], self.walks.start(), true);
        while let Some(x) = todo.pop() {
            if !self.is_open(x)? || !seen.insert(x) { continue }
            self.el.a.tick(0)?;
            if matches!(self.el.a.get(x), N::Meta(_)) && !self.context.contains(&x) {
                if !self.scope.contains(&x) { return Ok(None) }
                everywhere = false;
            }
            todo.extend(self.el.a.get(x).children());
        }
        Ok(Some(everywhere))
    }

    fn normal(&mut self, x: Local) -> Result<Local> {
        Ok(match self.el.a.get(x) {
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
        })
    }

    fn body(&mut self, id: u32, levels: u32) -> Result<Option<Local>> {
        if let Some(&body) = self.bodies.get(&(id, levels)) { return Ok(Some(body)) }
        let Some(&Some(body)) = self.el.module.definitions.get(id as usize) else { return Ok(None) };
        let body = self.el.a.import(self.el.module, body, levels, 0)?;
        let body = self.copy(body)?;
        self.bodies.insert((id, levels), body);
        Ok(Some(body))
    }

    /// Repeated calls often use the same body with the same few
    /// arguments. Only the suffix up to its last free variable matters.
    /// The length still matters when some outer variables move down.
    fn expanded(&mut self, body: Local, args: &[Local]) -> Result<Local> {
        let about = self.el.a.about[body.index()];
        let n = (about.loose as usize).min(args.len());
        if n == 0 { return Ok(body) }
        let args = &args[args.len() - n..];
        if let N::Var(i) = self.el.a.get(body) && (i as usize) < n {
            return Ok(args[n - 1 - i as usize])
        }
        let mut used = [Local::NAT; 6];
        if n > used.len() { return self.el.a.instantiate(body, args) }
        for (i, &x) in args.iter().rev().enumerate() {
            if !about.lacks(i as u32, 1) { used[i] = x }
        }
        let key = (body, n as u8, used);
        if let Some(&x) = self.expanded.get(&key) { return Ok(x) }
        let x = self.el.a.instantiate(body, args)?;
        self.expanded.insert(key, x);
        Ok(x)
    }

    fn applied(&mut self, mut f: Local, mut args: &[Local]) -> Result<Local> {
        while !args.is_empty() {
            let mut n = 0;
            while n < args.len() && let N::Lam(_, body) = self.el.a.get(f) { (f, n) = (body, n + 1) }
            if n == 0 { return self.el.a.apply(f, args) }
            f = self.expanded(f, &args[..n])?;
            args = &args[n..];
        }
        Ok(f)
    }

    fn start(&mut self, id: u32, levels: u32) -> Result<Start> {
        if let Some(f) = self.starts.get(&(id, levels)) { return Ok(f.clone()) }
        let Some(mut body) = self.body(id, levels)? else { return Ok(Start::Inert) };
        let mut params = 0;
        while let N::Lam(_, b) = self.el.a.get(body) { params += 1; body = b }
        let (head, mut parts) = self.el.a.head_args(body);
        let start = match head {
            N::Rec(rec, _) => match self.recursion(rec) {
                Some((at, _)) if at < parts.len() => Start::Match(Rc::new(Frame { params, head, parts, at })),
                _ => Start::Other,
            },
            N::ElimNat(_, _, _, n) => {
                // Keep the arguments applied to the result of the match.
                parts.insert(0, n);
                Start::Match(Rc::new(Frame { params, head, at: 0, parts }))
            }
            N::Global(next, _) => {
                let m = &self.el.module;
                if matches!(m.definitions.get(next as usize), Some(Some(_))) || m.observations.contains_key(&next) { Start::Other } else { Start::Inert }
            }
            // An argument can be what comes first.
            N::Var(_) | N::Lam(..) => Start::Other,
            _ => Start::Inert,
        };
        self.starts.insert((id, levels), start.clone());
        Ok(start)
    }

    /// A part of a body, for a call with these arguments.
    fn part(&mut self, frame: &Frame, part: Local, args: &[Local]) -> Result<Local> {
        self.expanded(part, &args[..frame.params])
    }

    /// Put the call's arguments and the constructor fields into the chosen
    /// arm together. The arguments after the match are outside the arm.
    fn arm_value(&mut self, frame: &Frame, args: &[Local], mut body: Local, fields: &[Local]) -> Result<Entered> {
        let mut n = 0;
        while n < fields.len() && let N::Lam(_, b) = self.el.a.get(body) {
            body = b;
            n += 1;
        }
        let mut x = if n == 0 { self.part(frame, body, args)? } else {
            let mut actual = Vec::with_capacity(frame.params + n);
            actual.extend_from_slice(&args[..frame.params]);
            actual.extend_from_slice(&fields[..n]);
            self.expanded(body, &actual)?
        };
        x = self.el.a.apply(x, &fields[n..])?;
        for &a in &frame.parts[frame.at + 1..] {
            let a = self.part(frame, a, args)?;
            x = self.el.a.put(N::App(x, a))?;
        }
        self.el.a.apply(x, &args[frame.params..]).map(Entered::Stepped)
    }

    /// One step of a call, or what it waits for, looking at no more of the body
    /// than that takes.
    fn entered(&mut self, id: u32, levels: u32, args: &[Local]) -> Result<Entered> {
        let frame = match self.start(id, levels)? {
            Start::Match(f) if f.params <= args.len() => f,
            Start::Inert => return Ok(Entered::Never),
            _ => return Ok(Entered::Unknown),
        };
        let on = self.part(&frame, frame.parts[frame.at], args)?;
        let on = self.value(on)?;
        // A match returning a function may discard some arguments to
        // that function. Otherwise let the usual recursive evaluator
        // use what is already known about the arguments of the call.
        if let N::ElimNat(_, base, step, _) = frame.head {
            if args.len() == frame.params { return Ok(Entered::Unknown) }
            let less = match self.el.a.get(on) {
                N::Zero | N::Lit(0) => return self.arm_value(&frame, args, base, &[]),
                N::Succ(p) => p,
                node @ (N::Lit(_) | N::Big(_)) => self.el.a.pred(node)?,
                _ => return Ok(Entered::Stuck(on)),
            };
            // When the induction hypothesis can be written as the named
            // call, neither the motive nor the base case has to be copied.
            let Some(fold) = self.fold(id, levels, args.len())? else { return Ok(Entered::Unknown) };
            let Some(ih) = self.recalled(id, levels, &fold, args, less)? else { return Ok(Entered::Unknown) };
            return self.arm_value(&frame, args, step, &[less, ih])
        }
        let N::Rec(rec, _) = frame.head else { unreachable!() };
        let family = self.el.module.recursors[&rec];
        let Some(value) = self.made(family, on)? else { return Ok(Entered::Stuck(on)) };
        let (N::Global(ctor, _), mut fields) = self.el.a.head_args(value) else { return Ok(Entered::Unknown) };
        let f = &self.el.module.families[&family];
        if !f.has_constructor(ctor) { return Ok(Entered::Unknown) }
        // The branches come before the indices and the value.
        let (params, branch) = (self.el.module.modes_of(family).len(), f.branch(ctor, frame.at));
        let (arity, children) = f.contents((ctor - f.first_ctor()) as usize);
        if fields.len() != params + arity { return Ok(Entered::Unknown) }
        if !children.is_empty() {
            // A plain recursor takes one induction hypothesis per recursive
            // field, after all the fields and in constructor order.
            if !f.is_plain() || args.len() == frame.params { return Ok(Entered::Unknown) }
            let Some(fold) = self.fold(id, levels, args.len())? else { return Ok(Entered::Unknown) };
            for i in children {
                let Some(ih) = self.recalled(id, levels, &fold, args, fields[params + i])? else { return Ok(Entered::Unknown) };
                fields.push(ih);
            }
        }
        self.arm_value(&frame, args, frame.parts[branch], &fields[params..])
    }

    /// Whether a closed value isn't written with constructors. It can name one
    /// that is.
    fn is_constant(&mut self, x: Local) -> Result<bool> {
        Ok(matches!(self.el.a.head_of(x), N::Global(c, _) if self.el.module.built_by(c).is_none()) && self.el.a.is_closed(x) && !self.is_open(x)?)
    }

    /// What a match on this value sees. The value is evaluated already, so
    /// doing that again to a stuck one would only repeat work. None if nothing
    /// shows a constructor.
    pub(super) fn made(&mut self, family: u32, x: Local) -> Result<Option<Local>> {
        let head = self.el.a.head_of(x);
        if matches!(head, N::Global(c, _) if self.el.module.families[&family].has_constructor(c)) { return Ok(Some(x)) }
        if self.is_constant(x)? {
            let value = self.el.a.whnf(self.el.module, x, self.d)?;
            return self.copy(value).map(Some)
        }
        match self.maker(x)? { Some(value) => self.value(value).map(Some), None => Ok(None) }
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
                    let p = if matches!(self.el.a.get(p), N::Pair(..)) { p } else { self.value(p)? };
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
                    // A projection or a match may discard nearly the whole
                    // call. Normalize all arguments only if the call stays.
                    if let Some(y) = self.selected(id, levels, &args)? { x = y; continue }
                    for a in &mut args { *a = self.value(*a)?; }
                    if let Some(x) = self.packed(id, &args)? { return Ok(x) }
                    self.blocker = None;
                    if let Some(y) = self.step(id, levels, &args)? { x = y; continue }
                    if let Some(on) = self.blocker.take() {
                        let h = self.el.a.put(h)?;
                        let y = self.el.a.apply(h, &args)?;
                        self.block(y, on)?;
                        return Ok(y);
                    }
                }
                _ => for a in &mut args { *a = self.value(*a)?; },
            }
            let h = self.el.a.put(h)?;
            return self.el.a.apply(h, &args);
        }
    }

    /// Take a step that only needs the record or the scrutinee. Leave
    /// dictionaries, arithmetic and calls kept for rules to `step`.
    fn selected(&mut self, id: u32, levels: u32, args: &[Local]) -> Result<Option<Local>> {
        if args.is_empty() || self.kept.contains(&id) { return Ok(None) }
        if let Some(&(family, _)) = self.el.module.observations.get(&id) {
            let f = &self.el.module.families[&family];
            let params = f.params.len();
            if !f.eta || f.class || args.len() <= params { return Ok(None) }
            let mut record = args[params];
            // Follow short chains of constructors and lets without evaluating
            // the fields. A neutral record still gets the usual full reduction.
            for _ in 0..16 {
                self.el.a.tick(self.d)?;
                let (head, parts) = self.el.a.head_args(record);
                match head {
                    N::Global(ctor, _) if ctor == family + 1 => {
                        let at = params + (id - family - 2) as usize;
                        let Some(&field) = parts.get(at) else { return Ok(None) };
                        return self.el.a.apply(field, &args[params + 1..]).map(Some)
                    }
                    N::Lam(..) if !parts.is_empty() => record = self.el.a.beta(record)?,
                    N::Global(g, ls) if !self.kept.contains(&g) && !self.known.contains_key(&g)
                        && (self.listed.contains(&g) || self.is_small(g)?) => {
                        let Some(body) = self.body(g, ls)? else { break };
                        record = self.applied(body, &parts)?;
                    }
                    _ => break,
                }
            }
        } else if matches!(self.el.module.definitions.get(id as usize), Some(Some(_)))
            && self.known.get(&id).is_none_or(|k| matches!(k, Known::And | Known::Or | Known::Not))
            && let Start::Match(frame) = self.start(id, levels)?
            && frame.params <= args.len()
            && matches!(self.el.a.get(frame.parts[frame.at]), N::Var(_))
            && let Entered::Stepped(y) = self.entered(id, levels, args)?
        {
            return Ok(Some(y))
        }
        Ok(None)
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
                Known::Beq if args.len() == 4 => return self.compared(args),
                Known::Le | Known::Lt => return Ok(None),
                Known::Number if args.len() == 2 && matches!(self.el.a.head_of(args[1]), N::Global(c, _) if self.el.module.built_by(c).is_some()) => {}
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
                // Both go down on their first argument.
                Known::Plus if args.len() == 2 && matches!(self.el.a.get(args[0]), N::Lit(0)) => return Ok(Some(args[1])),
                Known::Times if args.len() == 2 && matches!(self.el.a.get(args[0]), N::Lit(0)) => return Ok(Some(args[0])),
                Known::Plus | Known::Times | Known::Arithmetic | Known::Same | Known::Over | Known::Rest | Known::Minus | Known::AtMost =>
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
        if let (Some(&k), &[a, b]) = (self.known.get(&id), args) && let (N::Lit(a), N::Lit(b)) = (self.el.a.get(a), self.el.a.get(b)) {
            let number = match k {
                Known::Plus => a.checked_add(b),
                Known::Times => a.checked_mul(b),
                Known::Minus => Some(a.saturating_sub(b)),
                Known::Over => a.checked_div(b),
                Known::Rest => a.checked_rem(b),
                Known::Arithmetic => u32::try_from(b).ok().and_then(|b| a.checked_pow(b)),
                Known::Same => return Ok(Some(self.truth[usize::from(a == b)])),
                Known::AtMost => return Ok(Some(self.truth[usize::from(a <= b)])),
                _ => None,
            };
            if let Some(n) = number { return self.el.a.put(N::Lit(n)).map(Some) }
        }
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
            && let Some(beq) = self.named(Known::Beq)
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
            let N::Global(c, _) = self.el.a.head_of(made) else { return Ok(None) };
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
        if self.blocked.get(&x).is_some() { return Ok(true) }
        Ok(matches!(self.el.a.head_of(x), N::Rec(..) | N::ElimNat(..) | N::J(..)))
    }

    /// Whether `beq(x, y)` is the method `id`.
    fn is_test(&mut self, beq: u32, id: u32) -> Result<bool> {
        let levels = self.lowest(beq)?;
        let Some(mut body) = self.body(beq, levels)? else { return Ok(false) };
        while let N::Lam(_, inner) = self.el.a.get(body) { body = inner }
        Ok(matches!(self.el.a.head_of(body), N::Global(i, _) if i == id))
    }

    /// `beq(a, b)` for two values. The test is left alone if either is unknown.
    fn compared(&mut self, args: &[Local]) -> Result<Option<Local>> {
        let &[ty, test, a, b] = args else { return Ok(None) };
        if a == b && !self.is_open(a)? && self.el.a.is_closed(a) { return Ok(Some(self.truth[1])) }
        let (ha, hb) = (self.el.a.head_of(a), self.el.a.head_of(b));
        let literal = |n| matches!(n, N::Lit(_) | N::Big(_));
        if literal(ha) && literal(hb) { return Ok(Some(self.truth[usize::from(ha == hb)])) }
        let built = |g: &Self, n| matches!(n, N::Global(id, _) if g.el.module.built_by(id).is_some());
        let word = matches!(self.el.a.head_of(ty), N::Global(id, _) if self.el.module.known("BitVec") == Some(id));
        let beq = self.named(Known::Beq).unwrap();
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
        // A record is as good as its fields.
        if let Some(&family) = self.el.module.recursors.get(&id) && !self.el.module.families[&family].eta {
            let Some(value) = self.made(family, args[at])? else { return Ok(None) };
            args[at] = value;
        }
        let args = &args[..];
        let mut stack: Vec<_> = args.iter().rev().copied().collect();
        let Some(mut x) = self.el.a.iota(self.el.module, id, levels, &mut stack, self.d)? else { return Ok(None) };
        if let Some((id, levels, fold, all)) = call {
            let family = self.el.module.recursors[&match h { N::Rec(id, _) => id, _ => unreachable!() }];
            let target = self.el.a.head_of(args[at]);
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
        let mut args = all[..all.len().min(fold.params)].to_vec();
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
        match self.entered(id, levels, args)? {
            Entered::Never => return Ok(None),
            Entered::Stuck(on) if !self.opening => { self.blocker = Some(on); return Ok(None) }
            Entered::Stepped(x) => { self.blocker = None; return Ok(Some(x)) }
            _ => {}
        }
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
        Ok(Some(Fold { subject, extra, index, params: n as usize }))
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

    /// If `id` is a short non-branching wrapper (such as `Bits::bit` calling
    /// `BitVec::getLsbD`), return the non-constructor global at its body head.
    pub(super) fn is_pure_wrapper(&mut self, id: u32) -> Result<Option<u32>> {
        if self.known.contains_key(&id) { return Ok(None) }
        let levels = self.lowest(id)?;
        let Some(mut body) = self.body(id, levels)? else { return Ok(None) };
        let mut params = 0;
        while let N::Lam(_, inner) = self.el.a.get(body) { body = inner; params += 1; }
        if params == 0 || !self.is_wrapper(body) { return Ok(None) }
        match self.el.a.head_of(body) {
            N::Global(target, _) if self.el.module.built_by(target).is_none() => Ok(Some(target)),
            _ => Ok(None),
        }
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
                    // Another name for a type, such as `u8`.
                    N::Global(ty, _) if params == 0 => self.el.module.families.contains_key(&ty) && self.is_wrapper(body),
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
        // Only definitions and the fixed stop set matter here. Branch
        // equations and the values computed from them play no part.
        if let Some(&y) = self.exposed.get(&x) { return Ok(y) }
        let y = self.el.a.expose(self.el.module, x, &|id| matches!(self.known.get(&id), Some(Known::Le | Known::Lt)), self.d)?;
        let y = self.copy(y)?;
        self.exposed.insert(x, y);
        Ok(y)
    }
}
