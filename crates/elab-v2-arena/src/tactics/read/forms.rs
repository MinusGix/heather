//! The registered theorems, and how one is used for a source expression.
use super::*;

/// A theorem that ends in one of three ways. Its parameters are numbered from
/// the outside, and `Var(0)` is the last of them.
pub(super) struct Rule { pub id: u32, pub head: u32, binders: Vec<Binder>, pub args: Vec<Local>, pub does: Does }

pub(super) enum Does {
    /// `Computes(op, (xs…), e)`
    Op { op: Local, xs: Vec<usize>, e: Local },
    /// `toNat(x) == e`
    Holds { x: Local },
    /// `e == f`
    Same { ty: Local, e: Local, f: Local },
}

struct Binder { ty: Local, kind: Kind }

enum Kind {
    /// Given by the expression, or by a premise about it.
    Plain,
    Width,
    /// `toNat(x) == m`: the word `x` holds the number `m`.
    Holds { x: usize, m: Local },
    /// The buffer fits in memory.
    Small { of: usize },
    /// A test that has to come out as `want` before the code is run.
    Test { test: Local, want: Local },
}

/// Why a rule applies, given that the buffers in scope fit in memory.
#[derive(Clone)]
pub(super) enum Reason { Is(Fun), Small(usize, Ty, Fun), By(Local, Rc<Vec<Reason>>) }

pub(super) type Found = Vec<Option<Src>>;
/// The parameters of a rule, the reasons for them, and where its places are.
type Filled = (Vec<Local>, Vec<Reason>, HashMap<usize, (usize, Ty)>);

/// A number, the word that holds it, and why.
pub(super) struct Number { pub m: Local, pub x: Local, pub width: Width, pub at: usize, pub why: Reason }

impl Reader<'_, '_, '_> {
    pub(super) fn load(&mut self) -> Result<()> {
        for table in ["native", "spec"] { self.t.el.module.reads.borrow_mut().record_table(table); }
        let ids = self.t.el.module.registrations.native.clone();
        for id in ids {
            let ls = vec![0; self.t.el.module.arity(id).into()];
            let ls = self.t.el.a.levels.list(ls)?;
            let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "invalid rule")?;
            let ty = self.t.el.a.import(self.t.el.module, ty, ls, 0)?;
            let mut ty = self.t.copy(ty)?;
            let mut domains = vec![];
            while let N::Pi(a, b) = self.t.el.a.get(ty) { domains.push(a); ty = b; }
            let opened = if matches!(self.t.el.a.get(ty), N::Id(..)) || !domains.is_empty() { ty } else { self.t.whnf(ty)? };
            let (head, args) = self.t.el.a.head_args(opened);
            let native = self.t.id("NativeCode");
            if matches!(head, N::Global(i, _) if i == native) {
                if domains.is_empty() && let N::Global(f, _) = self.t.el.a.get(args[1]) { self.natives.entry(f).or_insert(id); }
                continue
            }
            let Some((head, rule)) = self.rule(id, domains, head, &args)? else {
                let name = self.t.el.module.global_name(id);
                return Err(err(format!("`read`: `{name}` is registered, but it doesn't end in `Computes(…)` or an equation")))
            };
            self.rules.entry(head).or_default().push(Rc::new(rule));
        }
        // One operation is better than an equation that says how to do without.
        for rules in self.rules.values_mut() { rules.sort_by_key(|r| (matches!(r.does, Does::Same { .. }), r.id)); }
        Ok(())
    }

    fn rule(&mut self, id: u32, domains: Vec<Local>, head: N, args: &[Local]) -> Result<Option<(u32, Rule)>> {
        let count = domains.len();
        let to_nat = self.to_nat;
        let word_of = |t: &Terms<'_, '_, '_>, x: Local| match t.el.a.head_args(x) {
            (N::Global(i, _), args) if i == to_nat => Some(args[1]),
            _ => None,
        };
        let (does, e) = match head {
            N::Global(i, _) if i == self.t.id("Computes") => {
                let (mut xs, mut rest) = (vec![], args[1]);
                while let (N::Global(_, _), parts) = self.t.el.a.head_args(rest) && let [_, _, x, more] = parts[..] {
                    let N::Var(i) = self.t.el.a.get(x) else { return Ok(None) };
                    xs.push(count - 1 - i as usize);
                    rest = more;
                }
                (Does::Op { op: args[0], xs, e: args[2] }, args[2])
            }
            N::Id(ty, a, b) => match word_of(&self.t, a) {
                Some(x) => (Does::Holds { x }, b),
                None => (Does::Same { ty, e: a, f: b }, a),
            },
            _ => return Ok(None),
        };
        let (N::Global(head, _), args) = self.t.el.a.head_args(e) else { return Ok(None) };
        let mut binders = vec![];
        for (i, &ty) in domains.iter().enumerate() {
            let place = |j: u32| i - 1 - j as usize;
            let kind = match self.t.el.a.head_args(ty) {
                (N::Global(w, _), _) if Some(w) == self.t.el.module.built_by(self.t.id("Width::w8")) => Kind::Width,
                (N::Global(s, _), args) if s == self.t.id("small") => match self.t.el.a.get(args[1]) {
                    N::Var(j) => Kind::Small { of: place(j) },
                    _ => Kind::Plain,
                },
                (N::Id(_, a, b), _) => match word_of(&self.t, a).map(|x| self.t.el.a.get(x)) {
                    Some(N::Var(j)) => Kind::Holds { x: place(j), m: b },
                    _ => match self.t.el.a.get(b) {
                        N::Global(c, _) if self.t.el.module.built_by(c) == Some(self.boolean) => Kind::Test { test: a, want: b },
                        _ => Kind::Plain,
                    },
                },
                _ => Kind::Plain,
            };
            binders.push(Binder { ty, kind });
        }
        Ok(Some((head, Rule { id, head, binders, args, does })))
    }

    // Matching.

    /// What a rule's parameters are for these arguments, if it applies.
    pub(super) fn applies(&mut self, rule: &Rule, args: &[Src]) -> Result<Option<Found>> {
        if args.len() < rule.args.len() { return Ok(None) }
        let mut found = vec![None; rule.binders.len()];
        let mut later = vec![];
        for (&pattern, arg) in rule.args.iter().zip(args) {
            if !self.fit(pattern, arg, &mut found, &mut later)? { return Ok(None) }
        }
        for (pattern, arg) in later {
            let env = self.filled(&found);
            let Ok(x) = self.t.term(&Src { x: pattern, ..env }) else { return Ok(None) };
            let y = self.t.term(&arg)?;
            if self.t.el.a.attempt(self.t.el.module, x, y, false).is_err() { return Ok(None) }
        }
        for (i, b) in rule.binders.iter().enumerate() {
            if let (Kind::Test { test, want }, None) = (&b.kind, &found[i]) {
                let env = self.filled(&found[..i]);
                let x = self.t.term(&Src { x: *test, ..env })?;
                if self.settled(x, *want)?.is_none() { return Ok(None) }
            }
        }
        Ok(Some(found))
    }

    /// An environment with what was found so far. A gap can only be used by a
    /// premise that isn't looked at yet.
    pub(super) fn filled(&self, found: &[Option<Src>]) -> Src {
        let mut env = self.t.src(Local::NAT);
        for x in found {
            let x = x.as_ref().map_or(Local::NAT, |x| x.x);
            env = self.t.bind(&env, Local::NAT, x);
        }
        env
    }

    fn fit(&mut self, pattern: Local, arg: &Src, found: &mut Found, later: &mut Vec<(Local, Src)>) -> Result<bool> {
        let count = found.len();
        match self.t.el.a.get(pattern) {
            N::Var(i) => {
                let i = count - 1 - i as usize;
                if found[i].is_some() { later.push((pattern, arg.clone())); return Ok(true) }
                let x = self.t.term(arg)?;
                found[i] = Some(Src { of: arg.of.clone(), ..self.t.src(x) });
                Ok(true)
            }
            N::Succ(p) => {
                let x = self.t.term(arg)?;
                let x = self.t.whnf(x)?;
                let y = match self.t.el.a.get(x) {
                    N::Succ(y) => y,
                    N::Lit(n) if n > 0 => self.t.put(N::Lit(n - 1))?,
                    _ => return Ok(false),
                };
                self.fit(p, &self.t.src(y), found, later)
            }
            _ => {
                let (N::Global(g, _), patterns) = self.t.el.a.head_args(pattern) else { later.push((pattern, arg.clone())); return Ok(true) };
                if g == self.t.id("bits") && let N::Var(i) = self.t.el.a.get(patterns[0]) {
                    let i = count - 1 - i as usize;
                    if found[i].is_some() { later.push((pattern, arg.clone())); return Ok(true) }
                    let n = self.t.term(arg)?;
                    let Some(w) = self.width(n)? else { return Ok(false) };
                    let w = self.t.width(w)?;
                    found[i] = Some(self.t.src(w));
                    return Ok(true)
                }
                let mut x = self.t.term(arg)?;
                // Open one name at a time, since the pattern may stop at any.
                for _ in 0..16 {
                    if let (N::Global(h, _), args) = self.t.el.a.head_args(x) && h == g && args.len() == patterns.len() {
                        for (p, a) in patterns.into_iter().zip(args) {
                            if !self.fit(p, &self.t.src(a), found, later)? { return Ok(false) }
                        }
                        return Ok(true)
                    }
                    let y = if matches!(self.t.el.a.head_of(x), N::Global(..)) {
                        let y = self.t.el.a.unfold(self.t.el.module, x)?;
                        self.t.copy(y)?
                    } else { x };
                    let y = if y == x { self.t.whnf(x)? } else { y };
                    if y == x { break }
                    x = y;
                }
                Ok(false)
            }
        }
    }

    // Use.

    /// Read what a rule needs, and give each of its parameters.
    fn fill(&mut self, rule: &Rule, found: Found, line: &mut Line) -> Result<Filled> {
        let count = rule.binders.len();
        let mut found = found;
        // Tests on numbers don't say how wide the words should be.
        for i in 0..count {
            if matches!(rule.binders[i].kind, Kind::Width) && found[i].is_none() {
                let mut widest = None;
                for j in 0..count {
                    let Kind::Holds { m, .. } = rule.binders[j].kind else { continue };
                    let env = self.filled(&found[..j]);
                    widest = widest.max(self.natural(&Src { x: m, ..env })?);
                }
                let w = self.t.width(widest.unwrap_or(Width::W64))?;
                found[i] = Some(self.t.src(w));
            }
        }
        let mut terms: Vec<Option<Local>> = vec![None; count];
        let mut whys: Vec<Option<Reason>> = vec![None; count];
        let mut places = HashMap::default();
        for i in 0..count {
            if terms[i].is_some() { continue }
            let env = |me: &Self, terms: &[Option<Local>], n: usize| {
                let mut env = me.t.src(Local::NAT);
                for x in &terms[..n] { env = me.t.bind(&env, Local::NAT, x.unwrap_or(Local::NAT)); }
                env
            };
            let here = env(self, &terms, i);
            let ty = self.t.term(&Src { x: rule.binders[i].ty, ..here.clone() })?;
            let x = if let Some(src) = &found[i] {
                if self.machine(ty)?.is_some() {
                    let held = self.value(&Exp { head: src.clone(), args: vec![] }, ty, line)?;
                    places.insert(i, held.at[0]);
                    self.held(held.term)?
                } else { src.x }
            } else {
                match rule.binders[i].kind {
                    Kind::Small { of } => {
                        let t = self.small_type(rule.binders[i].ty, &here)?;
                        let v = terms[of].unwrap();
                        whys[i] = Some(Reason::Small(places[&of].0, t, self.t.name(v)?));
                        terms[i] = Some(Local::NAT);
                        continue
                    }
                    Kind::Test { test, want } => {
                        let test = self.t.term(&Src { x: test, ..here })?;
                        self.settled(test, want)?.ok_or_else(|| err("`read`: a test of a rule came out in another way than before"))?
                    }
                    _ => {
                        // A word that a later premise asks to hold a number.
                        let premise = rule.binders.iter().enumerate().find_map(|(j, b)| match b.kind {
                            Kind::Holds { x, m } if x == i => Some((j, m)),
                            _ => None,
                        });
                        let (Some((j, m)), Some(Ty::Word(w))) = (premise, self.machine(ty)?) else {
                            let name = self.t.el.module.global_name(rule.id);
                            return Err(err(format!("`read`: nothing says what parameter {} of `{name}` is", i + 1)))
                        };
                        let filled = self.filled(&found[..j]);
                        let number = self.number(&Src { x: m, ..filled }, Some(w), line)?;
                        if number.width != w {
                            return self.refuse(number.m, "this number is in a word that is too wide to use here")
                        }
                        places.insert(i, (number.at, Ty::Word(w)));
                        // The number may be spelled with the values just read.
                        if let N::Var(k) = self.t.el.a.get(m) { terms[j - 1 - k as usize] = Some(number.m); }
                        terms[j] = Some(Local::NAT);
                        whys[j] = Some(number.why);
                        number.x
                    }
                }
            };
            terms[i] = Some(x);
        }
        let terms: Vec<_> = terms.into_iter().map(Option::unwrap).collect();
        let mut reasons = vec![];
        for (i, why) in whys.into_iter().enumerate() {
            reasons.push(match why { Some(why) => why, None => Reason::Is(self.t.name(terms[i])?) });
        }
        Ok((terms, reasons, places))
    }

    fn small_type(&mut self, premise: Local, env: &Src) -> Result<Ty> {
        let (_, args) = self.t.el.a.head_args(premise);
        let t = self.t.term(&Src { x: args[0], ..env.clone() })?;
        self.type_named(t)
    }

    /// The type that a term of type `Ty` computes to.
    fn type_named(&mut self, t: Local) -> Result<Ty> {
        let t = self.t.whnf(t)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(t) else { return Err(err("`read`: a rule's type isn't fixed")) };
        if id == self.t.id("Ty::bit") { return Ok(Ty::Bit) }
        let w = self.t.call("bits", &args)?;
        let Some(w) = self.width(w)? else { return Err(err("`read`: a rule's width isn't fixed")) };
        Ok(if id == self.t.id("Ty::word") { Ty::Word(w) } else { Ty::Buffer(w) })
    }

    fn with(&self, terms: &[Local]) -> Src {
        let mut env = self.t.src(Local::NAT);
        for &x in terms { env = self.t.bind(&env, Local::NAT, x); }
        env
    }

    pub(super) fn operation(&mut self, rule: &Rule, found: Found, line: &mut Line) -> Result<Held> {
        let (terms, reasons, places) = self.fill(rule, found, line)?;
        let Does::Op { op, xs, e } = &rule.does else { unreachable!() };
        let env = self.with(&terms);
        let op = self.t.term(&Src { x: *op, ..env.clone() })?;
        let x = self.t.term(&Src { x: *e, ..env })?;
        let gives = self.t.call("gives", &[op])?;
        let gives = self.type_named(gives)?;
        let xs = xs.iter().map(|i| (places[i], self.placed[places[i].0])).collect();
        let f = self.t.global_id(rule.id)?;
        self.set(op, xs, x, gives, Reason::By(f, reasons.into()), line)
    }

    /// `e == f`, with what `e` needs read first: the type, both sides and the
    /// proof. This leaves a proof in the context that the buffers in scope fit,
    /// which the premises of the rule can need.
    pub(super) fn equation(&mut self, rule: &Rule, found: Found, line: &mut Line) -> Result<[Local; 4]> {
        let (_, reasons, _) = self.fill(rule, found, line)?;
        let env = self.t.at(line.scope.env)?;
        let small = self.t.call("Small", &[line.scope.ts, env])?;
        self.t.ctx.push(small);
        let small = self.t.var(0)?;
        let terms = reasons.iter().map(|why| self.reason(why, &line.scope, small)).collect::<Result<Vec<_>>>()?;
        let Does::Same { ty, e, f } = rule.does else { unreachable!() };
        let env = self.with(&terms);
        let mut out = [ty, e, f, ty];
        for x in &mut out[..3] { *x = self.t.term(&Src { x: *x, ..env.clone() })?; }
        let proof = self.t.global_id(rule.id)?;
        out[3] = self.t.apply(proof, &terms)?;
        Ok(out)
    }

    // Numbers.

    /// The width of the word that already holds a number, if one does.
    fn natural(&mut self, m: &Src) -> Result<Option<Width>> {
        let x = self.t.term(m)?;
        let mut x = x;
        for _ in 0..8 {
            let (N::Global(id, _), args) = self.t.el.a.head_args(x) else { break };
            if id == self.to_nat { return self.width(args[0]) }
            if let Some(rules) = self.rules.get(&id)
                && rules.iter().any(|r| matches!(r.does, Does::Holds { .. })) { return Ok(Some(Width::W64)) }
            let Some(&Some(body)) = self.t.el.module.definitions.get(id as usize) else { break };
            let ls = vec![0; self.t.el.module.arity(id).into()];
            let ls = self.t.el.a.levels.list(ls)?;
            let body = self.t.el.a.import(self.t.el.module, body, ls, 0)?;
            let y = self.t.apply(body, &args)?;
            let y = self.t.el.a.beta(y)?;
            x = self.t.copy(y)?;
        }
        Ok(None)
    }

    /// Find or make a word that holds the number `m`.
    pub(super) fn number(&mut self, m: &Src, want: Option<Width>, line: &mut Line) -> Result<Number> {
        let view = self.view(Exp { head: m.clone(), args: vec![] }, line)?;
        let have = match view {
            View::ToNat(n, x) => {
                let Some(w) = self.width(n)? else { return self.refuse(n, "a word of this width has no register") };
                let word = self.t.word_type(w)?;
                let held = self.value(&Exp { head: x, args: vec![] }, word, line)?;
                let x = self.held(held.term)?;
                let f = self.t.global_id(self.to_nat)?;
                let m = self.t.apply(f, &[n, x])?;
                let nat = self.t.put(N::Nat)?;
                let why = self.t.refl(nat, m)?;
                Number { m, x, width: w, at: held.at[0].0, why: Reason::Is(self.t.name(why)?) }
            }
            View::Word(rule, found) => {
                let (terms, reasons, _) = self.fill(&rule, found, line)?;
                let Does::Holds { x } = rule.does else { unreachable!() };
                let env = self.with(&terms);
                let x = self.t.term(&Src { x, ..env.clone() })?;
                let mut m = self.t.global_id(rule.head)?;
                for &a in &rule.args { let a = self.t.term(&Src { x: a, ..env.clone() })?; m = self.t.apply(m, &[a])?; }
                let word = self.t.word_type(Width::W64)?;
                let held = self.value(&self.t.exp(x), word, line)?;
                let f = self.t.global_id(rule.id)?;
                Number { m, x, width: Width::W64, at: held.at[0].0, why: Reason::By(f, reasons.into()) }
            }
            View::Number(m) => {
                let Some(n) = self.literal(m)? else { return self.refuse(m, "no word holds this number") };
                let w = want.unwrap_or(Width::W64);
                if w != Width::W64 && n >= 1 << w.bits() { return self.refuse(m, &format!("this number doesn't fit in {} bits", w.bits())) }
                let width = self.t.width(w)?;
                let yes = self.small_data()?;
                let (x, why) = self.holds("Form::limit", &[width, m, yes])?;
                let held = self.constant_of(x, Ty::Word(w), line)?;
                return Ok(Number { m, x, width: w, at: held.at[0].0, why: Reason::Is(self.t.name(why)?) })
            }
            other => {
                let x = self.view_term(&other)?;
                return self.refuse(x, "no word holds this number, and there is no form for it. Compute with words, and use `toNat` for what is said about them")
            }
        };
        let Some(w) = want.filter(|&w| w > have.width) else { return Ok(have) };
        let (from, to) = (self.t.width(have.width)?, self.t.width(w)?);
        let yes = self.small_data()?;
        let f = self.t.global("Form::widened")?;
        let (x, _) = self.holds("Form::widened", &[from, to, have.x, have.m, Local::NAT, yes])?;
        let word = self.t.word_type(w)?;
        let held = self.value(&self.t.exp(x), word, line)?;
        let mut args = vec![];
        for y in [from, to, have.x, have.m] { args.push(Reason::Is(self.t.name(y)?)); }
        args.extend([have.why, Reason::Is(self.t.name(yes)?)]);
        Ok(Number { m: have.m, x, width: w, at: held.at[0].0, why: Reason::By(f, args.into()) })
    }

    /// The word that a theorem ending in `toNat(x) == m` is about.
    fn holds(&mut self, rule: &'static str, args: &[Local]) -> Result<(Local, Local)> {
        let id = self.t.id(rule);
        let mut ty = {
            let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "invalid rule")?;
            self.t.el.a.import(self.t.el.module, ty, 0, 0)?
        };
        for &x in args {
            let N::Pi(_, b) = self.t.el.a.get(ty) else { return Err(err("invalid rule")) };
            ty = self.t.sub(b, x)?;
        }
        let N::Id(_, a, _) = self.t.el.a.get(ty) else { return Err(err("invalid rule")) };
        let (_, parts) = self.t.el.a.head_args(a);
        let x = self.t.copy(parts[1])?;
        Ok((x, self.t.call(rule, args)?))
    }

    /// A reason as a proof. `small` says that the buffers in scope `s` fit.
    pub(super) fn reason(&mut self, why: &Reason, s: &Scope, small: Local) -> Result<Local> {
        match why {
            Reason::Is(x) => self.t.at(*x),
            &Reason::Small(n, t, v) => {
                let (ty, env, n, v) = (self.t.ty(t)?, self.t.at(s.env)?, self.t.number(n)?, self.t.at(v)?);
                let held = self.t.holds_at(t, v)?;
                self.t.call("small_held", &[s.ts, env, small, ty, n, v, held])
            }
            Reason::By(f, args) => {
                let args = args.iter().map(|a| self.reason(a, s, small)).collect::<Result<Vec<_>>>()?;
                self.t.apply(*f, &args)
            }
        }
    }
}
