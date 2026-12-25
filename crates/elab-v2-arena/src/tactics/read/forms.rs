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
    /// `e == f`. With `both`, `e` is a pair. The rule is found by its first part, and
    /// the second is known from then on.
    Same { ty: Local, e: Local, f: Local, both: bool },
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
    /// A sum, which the expression has the total of.
    Sum,
    /// What one of the two sums has more of constants than the other.
    Rest,
    /// This is so by working it out: `… == m` for one of those.
    Known { m: Local },
    /// A test that has to come out as `want` before the code is run.
    Test { test: Local, want: Local },
    /// An instance of a class, `given` by the expression or looked for. Without one, the next rule is tried.
    Instance { given: bool },
}

/// Why a rule applies, given that the buffers in scope fit in memory.
#[derive(Clone)]
pub(super) enum Reason { Is(Fun), Small(usize, Ty, Fun), By(Local, Rc<Vec<Reason>>), Of(Fun, Rc<Vec<Reason>>) }

pub(super) type Found = Vec<Option<Src>>;

/// An equation that a rule gives, with the reasons for its parameters.
pub(super) struct Same { rule: Rc<Rule>, reasons: Rc<Vec<Reason>> }

/// The parameters of a rule, the reasons for them, and where its places are.
type Filled = (Vec<Local>, Vec<Reason>, HashMap<usize, (usize, Ty)>);

/// `a + b`, or `k * a` or `a * k` with a constant, in the order in which they are
/// written. The number is the one of the function `*`. `Product` has no constant.
enum Parts { Plus([Local; 2]), Times(u32, Local, Local), Timed(u32, Local, Local), Product }

/// A number, the word that holds it, and why.
pub(super) struct Number { pub m: Local, pub x: Local, pub width: Width, pub at: usize, pub why: Reason }

/// A rule with an instance that didn't read an expression, and why.
pub(super) struct Missing { rule: u32, why: String, of: String, at: Option<Rc<Spot>>, is_loop: bool }

/// What a try can change, to take it back.
pub(super) struct Before { log: usize, level: usize, facts: usize, called: usize, missing: usize, passed: usize, in_vain: usize, steps: usize, scope: Scope, spot: Option<Rc<Spot>>, deep: usize, used: usize, outside: usize, again: bool }

impl Binder {
    fn asks(&self) -> bool { matches!(self.kind, Kind::Instance { given: false }) }
}

impl Rule {
    pub fn sums(&self) -> bool { self.binders.iter().any(|b| matches!(b.kind, Kind::Sum)) }
    /// Whether it needs an instance that isn't in the expression. `send_all(file, text)` has the one that
    /// says how `file` is written to, so an equation about it doesn't ask.
    pub fn asks(&self) -> bool { self.binders.iter().any(Binder::asks) }
}

/// Whether there is a rule that finds a word for what this function gives.
pub(super) fn holds_numbers(rules: &HashMap<u32, Vec<Rc<Rule>>>, id: u32) -> bool { rules.get(&id).is_some_and(|rules| rules.iter().any(|r| matches!(r.does, Does::Holds { .. }))) }

impl Reader<'_, '_, '_> {
    pub(super) fn load(&mut self) -> Result<()> {
        for table in ["native", "spec"] { self.t.el.module.reads.borrow_mut().record_table(table); }
        let ids = self.t.el.module.registrations.native.clone();
        for id in ids {
            let (domains, ty) = self.statement(id)?;
            let opened = if matches!(self.t.el.a.get(ty), N::Id(..)) || !domains.is_empty() { ty } else { self.t.whnf(ty)? };
            let (head, args) = self.t.el.a.head_args(opened);
            let [native, asking] = [Some(self.t.id("NativeCode")), self.t.optional("AskingCode")];
            if let N::Global(i, _) = head && (Some(i) == native || Some(i) == asking) {
                if Some(i) == asking { self.askers.insert(id); }
                // A generic function is given its types: `Native(f<Output>)`.
                if domains.is_empty() && let (N::Global(f, _), given) = self.t.el.a.head_args(args[1]) {
                    let all = self.natives.entry(f).or_default();
                    if all.iter().all(|x| x.0 != given) { all.push((given.to_vec(), id)); }
                }
                continue
            }
            let Some((head, rule)) = self.rule(id, domains, head, &args)? else {
                let name = self.t.el.module.global_name(id);
                return Err(err(format!("`read`: `{name}` is registered, but it doesn't end in `Computes(…)` or an equation")))
            };
            self.rules.entry(head).or_default().push(Rc::new(rule));
        }
        // One operation is better than an equation that says how to do without. And who
        // asks for an instance has better code for those that have one.
        for rules in self.rules.values_mut() { rules.sort_by_key(|r| (matches!(r.does, Does::Same { .. }), !r.asks(), r.id)); }
        Ok(())
    }

    /// What a theorem takes, and what it says about that.
    pub(super) fn statement(&mut self, id: u32) -> Result<(Vec<Local>, Local)> {
        let ls = vec![0; self.t.el.module.arity(id).into()];
        let ls = self.t.el.a.levels.list(ls)?;
        let ty = self.t.el.module.db.borrow().decl_type(id).map_err(|_| "invalid rule")?;
        let ty = self.t.el.a.import(self.t.el.module, ty, ls, 0)?;
        let mut ty = self.t.copy(ty)?;
        let mut domains = vec![];
        while let N::Pi(a, b) = self.t.el.a.get(ty) { domains.push(a); ty = b; }
        Ok((domains, ty))
    }

    /// A pattern alone, with as many parameters.
    pub(super) fn pattern(id: u32, count: usize, x: Local) -> Rule {
        let binders = (0..count).map(|_| Binder { ty: Local::NAT, kind: Kind::Plain }).collect();
        Rule { id, head: id, binders, args: vec![x], does: Does::Same { ty: Local::NAT, e: x, f: x, both: false } }
    }

    /// An equation that isn't registered, since the reader says itself where it applies.
    pub(super) fn named_rule(&mut self, name: &'static str) -> Result<Rc<Rule>> {
        let id = self.t.id(name);
        let (domains, ty) = self.statement(id)?;
        let (head, args) = self.t.el.a.head_args(ty);
        let Some((_, rule)) = self.rule(id, domains, head, &args)? else { return Err(err(format!("`read`: `{name}` isn't an equation"))) };
        Ok(Rc::new(rule))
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
                None => match self.t.pair(a) {
                    Some([_, _, first, _]) => (Does::Same { ty, e: a, f: b, both: true }, first),
                    None => (Does::Same { ty, e: a, f: b, both: false }, a),
                },
            },
            _ => return Ok(None),
        };
        let (N::Global(head, _), args) = self.t.el.a.head_args(e) else { return Ok(None) };
        let (mut binders, mut sums): (Vec<Binder>, _) = (vec![], false);
        for (i, &ty) in domains.iter().enumerate() {
            let place = |j: u32| i - 1 - j as usize;
            let kind = match self.t.el.a.head_args(ty) {
                (N::Global(w, _), _) if Some(w) == self.t.el.module.built_by(self.t.id("Width::w8")) => Kind::Width,
                (N::Global(s, _), _) if s == self.t.id("Sum") => { sums = true; Kind::Sum }
                (N::Nat, _) if sums => Kind::Rest,
                (N::Global(c, _), _) if self.t.el.module.families.get(&c).is_some_and(|f| f.class) => {
                    let mut given = false;
                    for &x in &args { given = given || self.t.el.a.depends_on(x, (domains.len() - 1 - i) as u32, self.t.d)?; }
                    Kind::Instance { given }
                }
                (N::Global(s, _), args) if s == self.t.id("small") => match self.t.el.a.get(args[1]) {
                    N::Var(j) => Kind::Small { of: place(j) },
                    _ => Kind::Plain,
                },
                (N::Id(_, a, b), _) => match word_of(&self.t, a).map(|x| self.t.el.a.get(x)) {
                    Some(N::Var(j)) => Kind::Holds { x: place(j), m: b },
                    _ => match self.t.el.a.get(b) {
                        N::Var(j) if sums && matches!(binders[place(j)].kind, Kind::Rest) => Kind::Known { m: b },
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
        // Types come first and values last. The types in a value are the ones that its
        // neighbours in the source are written with, as in `coming(from)` and `ended(from)`.
        for (&pattern, arg) in rule.args.iter().zip(args).rev() {
            if !self.fit(pattern, arg, &mut found, &mut later)? { return Ok(None) }
        }
        for (pattern, arg) in later {
            let env = self.filled(&found);
            let Ok(x) = self.t.term(&Src { x: pattern, ..env }) else { return Ok(None) };
            let y = self.t.term(&arg)?;
            if self.t.el.a.attempt(self.t.el.module, x, y, false).is_err() { return Ok(None) }
        }
        // The constants of a sum are known when it is taken apart.
        if rule.sums() { return Ok(Some(found)) }
        for (i, b) in rule.binders.iter().enumerate() {
            if let (Kind::Instance { .. }, None) = (&b.kind, &found[i]) {
                let env = self.filled(&found[..i]);
                let class = self.t.term(&Src { x: b.ty, ..env })?;
                let (class, about) = self.t.el.a.head_args(class);
                let about = about.into_iter().map(|x| self.taken_out(x)).collect::<Result<Vec<_>>>()?;
                let class = self.t.put(class)?;
                let class = self.t.apply(class, &about)?;
                let x = match self.instance(class)? { Ok(x) => self.numbers_known(x)?, Err(why) => {
                    let mut of = self.t.global_id(rule.head)?;
                    for a in args { let a = self.t.term(a)?; of = self.t.apply(of, &[a])?; }
                    let missing = self.missed(rule, of, why);
                    self.missing.push(missing);
                    return Ok(None)
                } };
                found[i] = Some(self.t.src(x));
            }
            if let (Kind::Test { test, want }, None) = (&b.kind, &found[i]) {
                let env = self.filled(&found[..i]);
                let x = self.t.term(&Src { x: *test, ..env })?;
                if self.settled(x, *want)?.is_none() { return Ok(None) }
            }
        }
        Ok(Some(found))
    }

    /// An instance with its numbers worked out: `8` for the lanes of a `Buffer(u32, m)`, and not a term
    /// with `m` in it.
    fn numbers_known(&mut self, x: Local) -> Result<Local> {
        let open = self.t.whnf(x)?;
        let (N::Global(id, ls), mut args) = self.t.el.a.head_args(open) else { return Ok(x) };
        let Some(family) = self.t.el.module.built_by(id) else { return Ok(x) };
        let params = self.t.el.module.families[&family].params.len();
        let (fields, mut any) = (self.statement(id)?.0, false);
        for (arg, ty) in args.iter_mut().zip(fields).skip(params) {
            if matches!(self.t.el.a.get(ty), N::Nat) && let Some(n) = self.literal(*arg)? { *arg = self.t.put(N::Lit(n))?; any = true; }
        }
        if !any { return Ok(x) }
        let head = self.t.put(N::Global(id, ls))?;
        self.t.apply(head, &args)
    }

    /// An instance of this class, over the variables in scope, or why there is none. The code is right
    /// without it, so nothing that ends the search ends the reading, such as that it takes too long. If two
    /// fit, any will do, since each is a proof. So the search ends with the first one. And the answer is the
    /// same whichever way the declaration around this is elaborated.
    fn instance(&mut self, class: Local) -> Result<std::result::Result<Local, String>> { self.searched(class, |el| el.any_instance(class)) }

    pub(super) fn searched(&mut self, class: Local, find: impl FnOnce(&mut Elab) -> Result<Local>) -> Result<std::result::Result<Local, String>> {
        let ctx = self.t.ctx.iter().map(|&ty| (None, ty)).collect();
        let outer = (std::mem::replace(self.t.el.ctx, ctx), std::mem::take(&mut self.t.el.locals));
        let (certain, rest) = (self.t.el.module.certain.replace(false), self.t.el.a.allot(crate::calls::TRIAL));
        // Whatever ends the search is undone.
        let found = self.t.el.tried(|el| match find(el).and_then(|x| el.a.zonk(x)) {
            Err(e) => Err(Box::new(Error { resource: false, ..*e })),
            found => found,
        })?;
        self.t.el.a.give_back(rest);
        self.t.el.module.certain.set(certain);
        (*self.t.el.ctx, self.t.el.locals) = outer;
        match found {
            Ok(x) => self.t.copy(x).map(Ok),
            Err(e) if e.message == crate::instance::NONE => Ok(Err(format!("there is no instance of `{}`", self.t.show(class)))),
            Err(e) if e.message == "fuel" => Ok(Err(format!("the search for an instance of `{}` takes too many steps", self.t.show(class)))),
            Err(e) => Ok(Err(format!("the search for an instance of `{}` ends with: {}", self.t.show(class), e.shown.as_deref().unwrap_or(&e.message)))),
        }
    }

    /// For a refusal at this spot: an instance that would have helped.
    pub(super) fn would_help(&self, at: &Rc<Spot>) -> Option<String> {
        let missing = self.missing.iter().find(|m| m.at.as_ref().is_some_and(|x| Rc::ptr_eq(x, at)))?;
        self.says(missing)
    }

    fn missed(&mut self, rule: &Rule, of: Local, why: String) -> Missing {
        Missing { rule: rule.id, why, of: self.t.show(of), at: self.spot.clone(), is_loop: rule.head == self.t.id("Loop::run") }
    }

    fn says(&self, missing: &Missing) -> Option<String> {
        Some(format!("`{}` could read `{}`, but {}", self.t.el.module.display_name(missing.rule)?, missing.of, missing.why))
    }

    /// Everything has been read. Say which loops could have had better code, and why they don't. If several equations were tried
    /// for one, the first says it.
    pub(super) fn remark(&self) {
        let mut remarks = self.t.el.module.remarks.borrow_mut();
        let mut told = HashSet::default();
        for missing in self.passed.iter().chain(&self.missing).filter(|m| m.is_loop) {
            if told.insert(&missing.of) && let Some(text) = self.says(missing) && !remarks.contains(&text) { remarks.push(text); }
        }
    }

    pub(super) fn before(&self, line: &Line) -> Before {
        Before {
            log: self.log.len(), level: self.t.level(), facts: self.facts.len(), called: self.called.len(), missing: self.missing.len(), passed: self.passed.len(),
            in_vain: self.in_vain.len(), steps: line.steps.len(), scope: line.scope.clone(), spot: self.spot.clone(), deep: self.deep,
            used: self.used.len(), outside: self.outside, again: self.again,
        }
    }

    /// Take back all that came after `before`, with the refusal that ended it.
    pub(super) fn take_back(&mut self, before: Before, line: &mut Line) {
        self.forget(before.log);
        self.t.ctx.truncate(before.level);
        self.facts.truncate(before.facts);
        self.called.truncate(before.called);
        self.missing.truncate(before.missing);
        self.passed.truncate(before.passed);
        self.in_vain.truncate(before.in_vain);
        line.steps.truncate(before.steps);
        self.used.truncate(before.used);
        // The places in scope then are as they were. What came after them wrote only behind.
        self.placed.truncate(before.scope.size);
        (self.outside, self.again) = (before.outside, before.again);
        (line.scope, self.spot, self.deep) = (before.scope, before.spot, before.deep);
        *self.t.el.module.blamed.borrow_mut() = None;
    }

    /// Whether what this view stands for can be read in another way, if this one ends in a refusal.
    pub(super) fn has_other_way(&self, view: &View) -> bool {
        matches!(view, View::Run(key, view::Run::Same(rule, _)) if rule.asks() && self.chosen != Some((rule.id, *key)))
    }

    /// Read what a rule with an instance makes of an expression. That can have something in it that
    /// can't be read, such as an operation on lanes that no instruction does. Nobody wrote that, so
    /// then everything is as before, and the answer is what is there without this rule. The report
    /// says why.
    pub(super) fn or_without<T>(&mut self, view: View, line: &mut Line, read: impl FnOnce(&mut Self, View, &mut Line) -> Result<T>) -> Result<std::result::Result<T, View>> {
        let View::Run(key, view::Run::Same(rule, _)) = &view else { return read(self, view, line).map(Ok) };
        let (rule, key) = (rule.clone(), *key);
        let x = self.view_term(&view)?;
        let (before, chosen, for_speed) = (self.before(line), self.chosen.replace((rule.id, key)), self.for_speed);
        self.for_speed |= rule.head == self.t.id("Loop::run");
        let out = read(self, view, line);
        (self.chosen, self.for_speed) = (chosen, for_speed);
        let e = match out {
            Ok(out) => {
                // What the equations before this one couldn't do doesn't matter any more.
                if rule.head == self.t.id("Loop::run") { let of = self.t.show(x); self.passed.retain(|m| !m.is_loop || m.of != of); }
                return Ok(Ok(out))
            }
            Err(e) => e,
        };
        if !self.t.el.module.cant_read(&e) { return Err(e) }
        self.take_back(before, line);
        let why = format!("what it gives can't be read. {}", e.message);
        let missed = self.missed(&rule, x, why);
        self.passed.push(missed);
        let e = self.t.exp(x);
        let again = self.spelled(&e)?;
        self.barred.extend([(rule.id, key), (rule.id, again)]);
        self.view(e, line).map(Err)
    }

    /// The classes that a rule asks for.
    pub(super) fn classes(&self, rule: &Rule) -> Vec<u32> {
        rule.binders.iter().filter(|b| b.asks()).filter_map(|b| match self.t.el.a.head_of(b.ty) { N::Global(id, _) => Some(id), _ => None }).collect()
    }

    /// `y` is the expression at `key` in another form, by a rule that asks for nothing. What was asked
    /// for in vain there isn't asked for again: a loop that counts with a number becomes one that
    /// counts with a word, and there is an equation with lanes for each of them.
    pub(super) fn same_in_vain(&mut self, rule: &Rule, key: Key, y: Local) -> Result<()> {
        if rule.asks() || !self.in_vain.iter().any(|x| x.0 == key) { return Ok(()) }
        let now = self.spelled(&self.t.exp(y))?;
        let all: Vec<_> = self.in_vain.iter().filter(|x| x.0 == key).map(|x| (now, x.1.clone(), true)).collect();
        self.in_vain.extend(all);
        Ok(())
    }

    /// Whether each number that a rule is about is in a word already, or is known.
    pub(super) fn has_words(&mut self, rule: &Rule, found: &Found) -> Result<bool> {
        for (j, b) in rule.binders.iter().enumerate() {
            let Kind::Holds { m, .. } = b.kind else { continue };
            let env = self.filled(&found[..j]);
            let m = self.t.term(&Src { x: m, ..env })?;
            if self.parts_of_sum(m)?.is_some() { return Ok(false) }
        }
        Ok(true)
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
                found[i] = Some(self.t.src(x));
                Ok(true)
            }
            N::Succ(p) => {
                let x = self.t.term(arg)?;
                let x = self.opened(x)?;
                let y = match self.t.el.a.get(x) {
                    N::Succ(y) => y,
                    N::Lit(n) if n > 0 => self.t.put(N::Lit(n - 1))?,
                    _ => return Ok(false),
                };
                self.fit(p, &self.t.src(y), found, later)
            }
            _ => {
                let (N::Global(g, _), patterns) = self.t.el.a.head_args(pattern) else { later.push((pattern, arg.clone())); return Ok(true) };
                if g == self.t.id("Sum::total") { return self.fit(patterns[0], arg, found, later) }
                if g == self.t.id("bits") {
                    // `bits(wider(w))`: the lanes say what `w` is, and then this is a number.
                    let N::Var(i) = self.t.el.a.get(patterns[0]) else { later.push((pattern, arg.clone())); return Ok(true) };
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
                        for (p, a) in patterns.into_iter().zip(args).rev() {
                            if !self.fit(p, &self.t.src(a), found, later)? { return Ok(false) }
                        }
                        return Ok(true)
                    }
                    let y = match self.t.el.a.head_of(x) {
                        N::Global(..) => self.t.el.a.open_once(self.t.el.module, x)?,
                        // A value that was put in the place of its variable.
                        N::Lam(..) => self.t.el.a.beta(x)?,
                        _ => x,
                    };
                    let y = self.t.copy(y)?;
                    let y = if y == x { self.opened(x)? } else { y };
                    if y == x { break }
                    x = y;
                }
                if let N::Lam(..) = self.t.el.a.get(x) && let Some(args) = self.written_with_inputs(g, patterns.len(), x)? {
                    for (p, a) in patterns.into_iter().zip(args) {
                        if !self.fit(p, &self.t.src(a), found, later)? { return Ok(false) }
                    }
                    return Ok(true)
                }
                // A name can stand for the same as what is there, as `Text` does for `List<u8>`.
                if patterns.is_empty() { later.push((pattern, arg.clone())); return Ok(true) }
                Ok(false)
            }
        }
    }

    /// What `f` is given, if `x` is `λ a b. f(given…, a, b)` with `count` things given.
    /// This is the function `f(given…)`, as in `λ a b => a + b`.
    fn written_with_inputs(&mut self, f: u32, count: usize, x: Local) -> Result<Option<Vec<Local>>> {
        let (mut body, mut inputs) = (x, 0);
        while let N::Lam(_, b) = self.t.el.a.get(body) { (body, inputs) = (b, inputs + 1); }
        for _ in 0..16 {
            if let (N::Global(h, _), mut args) = self.t.el.a.head_args(body) && h == f && args.len() == count + inputs {
                let last = args.split_off(count);
                if last.iter().enumerate().any(|(i, &a)| self.t.el.a.get(a) != N::Var((inputs - 1 - i) as u32)) { return Ok(None) }
                for a in &mut args {
                    for i in 0..inputs { if self.t.el.a.depends_on(*a, i as u32, self.t.d)? { return Ok(None) } }
                    for _ in 0..inputs { *a = self.t.without(*a)?; }
                }
                return Ok(Some(args))
            }
            let y = if matches!(self.t.el.a.head_of(body), N::Global(..)) { self.t.el.a.open_once(self.t.el.module, body)? } else { body };
            let y = if y == body { self.opened(body)? } else { self.t.copy(y)? };
            if y == body { return Ok(None) }
            body = y;
        }
        Ok(None)
    }

    // Use.

    /// Whether this is an equation that puts the call of a routine in the place of a function, such as `out.write(t) = Output::fill(out, t)`.
    pub(super) fn is_for_a_routine(&self, rule: &Rule) -> bool {
        let Does::Same { f, .. } = rule.does else { return false };
        matches!(self.t.el.a.head_args(f).0, N::Global(id, _) if self.natives.contains_key(&id))
    }

    /// Whether one of these rules is about such arguments, too.
    pub(super) fn fits_later(&mut self, rules: &[Rc<Rule>], args: &[Src]) -> Result<bool> {
        for rule in rules { if !rule.sums() && self.applies(rule, args)?.is_some() { return Ok(true) } }
        Ok(false)
    }

    /// Whether the lists that a rule needs have a place in the memory. A part of a vector as a text has none, and there are rules
    /// of its own for it.
    pub(super) fn has_place(&mut self, rule: &Rule, found: &Found, line: &mut Line) -> Result<bool> {
        for (i, binder) in rule.binders.iter().enumerate() {
            let Some(src) = &found[i] else { continue };
            // An equation can be about a text without a place, unless it leads to a routine.
            let equation = matches!(rule.does, Does::Same { .. }) && !rule.binders.iter().any(|b| matches!(b.kind, Kind::Small { of } if of == i));
            if equation && !self.is_for_a_routine(rule) { continue }
            let env = self.filled(&found[..i]);
            let ty = self.t.term(&Src { x: binder.ty, ..env })?;
            if equation {
                let x = self.t.term(src)?;
                if self.placeless(x, ty, line)? { return Ok(false) }
                continue
            }
            if !matches!(self.machine(ty)?, Some(Ty::Buffer(_))) { continue }
            let before = self.before(line);
            match self.value(&Exp { head: src.clone(), args: vec![] }, ty, line) {
                Ok(_) => {}
                Err(e) if !e.resource => { self.take_back(before, line); return Ok(false) }
                Err(e) => return Err(e),
            }
        }
        Ok(true)
    }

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
        // Those of the first sum, and those of the second.
        let mut constants: Vec<u64> = vec![];
        for i in 0..count {
            if terms[i].is_some() { continue }
            if let (Kind::Sum, Some(src)) = (&rule.binders[i].kind, &found[i]) {
                let mut known = 0;
                let (sum, m) = self.sum(src.x, 1, &mut known, line)?;
                constants.push(known);
                (whys[i], terms[i]) = (Some(sum), Some(m));
                continue
            }
            let env = |me: &Self, terms: &[Option<Local>], n: usize| {
                let mut env = me.t.src(Local::NAT);
                for x in &terms[..n] { env = me.t.bind(&env, Local::NAT, x.unwrap_or(Local::NAT)); }
                env
            };
            let here = env(self, &terms, i);
            let ty = self.t.term(&Src { x: rule.binders[i].ty, ..here.clone() })?;
            let x = if let Some(src) = &found[i] {
                if let Some(t) = self.machine(ty)? {
                    let value = Exp { head: src.clone(), args: vec![] };
                    // A joined text has no place. An equation can still be about it, as `write(out, s ++ t)` is.
                    let has_place = !matches!((&rule.does, t), (Does::Same { .. }, Ty::Buffer(_)))
                        || rule.binders.iter().any(|b| matches!(b.kind, Kind::Small { of } if of == i));
                    let before = if has_place { None } else { Some(self.before(line)) };
                    match (self.value(&value, ty, line), before) {
                        (Ok(held), _) => { places.insert(i, held.at[0]); self.held(held.term)? }
                        (Err(e), Some(before)) if !e.resource => { self.take_back(before, line); src.x }
                        (Err(e), _) => return Err(e),
                    }
                } else if matches!(&rule.does, Does::Op { xs, .. } if xs.contains(&i)) {
                    return self.refuse(src.x, "a vector register holds 16 bytes. Lanes have to fill one or more of them, and their number has to be known when the code is made")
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
                    Kind::Rest => {
                        let n = constants[0].saturating_sub(constants[1]);
                        constants.reverse();
                        self.t.put(N::Lit(n))?
                    }
                    Kind::Known { m } => {
                        let (nat, m) = (self.t.put(N::Nat)?, self.t.term(&Src { x: m, ..here })?);
                        self.t.refl(nat, m)?
                    }
                    // These compare constants, which can be large. The kernel does that fast.
                    Kind::Test { want, .. } if rule.sums() => {
                        let ty = self.t.global_id(self.boolean)?;
                        self.t.refl(ty, want)?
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
    pub(super) fn type_named(&mut self, t: Local) -> Result<Ty> {
        let t = self.t.whnf(t)?;
        let (N::Global(id, _), args) = self.t.el.a.head_args(t) else { return Err(err("`read`: a rule's type isn't fixed")) };
        if id == self.t.id("Ty::bit") { return Ok(Ty::Bit) }
        if id == self.t.id("Ty::owning") {
            // `owning(block(word(n)))`
            let kind = self.t.whnf(args[0])?;
            let item = match self.t.el.a.head_args(kind) { (N::Global(id, _), of) if id == self.t.id("Owning::Kind::block") => self.t.whnf(of[0])?, _ => return Err(err("`read`: there is no source type for what a rule takes or gives")) };
            let w = match self.t.el.a.head_args(item) { (N::Global(id, _), of) if id == self.t.id("Owning::Item::word") => self.width(of[0])?, _ => None };
            return w.map(Ty::Block).ok_or_else(|| err("`read`: a block of this isn't built yet"))
        }
        if id == self.t.id("Ty::thing") {
            let which = self.t.whnf(args[0])?;
            let (N::Global(which, _), _) = self.t.el.a.head_args(which) else { return Err(err("`read`: a rule's type isn't fixed")) };
            let lent = [("Lent::output", Lent::Output), ("Lent::errors", Lent::Errors), ("Lent::input", Lent::Input), ("Lent::disk", Lent::Disk), ("Lent::memory", Lent::Memory)];
            return lent.iter().find(|(name, _)| which == self.t.id(name)).map(|&(_, k)| Ty::Thing(k)).ok_or_else(|| err("`read`: a rule's type isn't fixed"))
        }
        if id == self.t.id("Ty::lanes") {
            let lane = self.t.whnf(args[1])?;
            let (head, of) = self.t.el.a.head_args(lane);
            if matches!(head, N::Global(id, _) if id == self.t.id("LaneTy::bit")) {
                let Some(n) = self.literal(args[0])? else { return Err(err("`read`: a rule's lanes aren't fixed")) };
                return Ok(Ty::Answers(n))
            }
            let w = match of[..] { [w] => { let w = self.t.call("bits", &[w])?; self.width(w)? } _ => None };
            let (Some(n), Some(w)) = (self.literal(args[0])?, w) else { return Err(err("`read`: a rule's lanes aren't fixed")) };
            return Ok(Ty::Lanes(n, w))
        }
        let w = self.t.call("bits", &args)?;
        let Some(w) = self.width(w)? else { return Err(err("`read`: a rule's width isn't fixed")) };
        Ok(if id == self.t.id("Ty::word") { Ty::Word(w) } else { Ty::Buffer(w) })
    }

    fn with(&self, terms: &[Local]) -> Src {
        let mut env = self.t.src(Local::NAT);
        for &x in terms { env = self.t.bind(&env, Local::NAT, x); }
        env
    }

    pub(super) fn operation(&mut self, rule: &Rule, found: Found, line: &mut Line) -> Result<Held> { self.operation_as(rule, found, None, line) }

    /// A new block, if its size is a sum in ℕ. For `Asking(f)` that can be more than a word can count. Then both words
    /// that the code asks with are the largest word, and it asks for too much, as the source does.
    fn new_block(&mut self, rule: &Rule, found: &Found, line: &mut Line) -> Result<Option<Held>> {
        let Does::Op { e, .. } = &rule.does else { unreachable!() };
        let (Some(w), Some(m)) = (found[0].clone(), found[3].clone()) else { return Ok(None) };
        let (w, m) = (self.t.term(&w)?, self.t.term(&m)?);
        let Err(sum) = self.count_of(m, line)? else { return Ok(None) };
        let parts = match self.parts_of_sum(sum)? { None | Some(Parts::Product) => return Ok(None), Some(parts) => parts };
        if !self.t.asks { return self.refuse(m, "a word may not be able to count so many places, and then the code can't go on. `Native::Asking(f)` in the place of `Native(f)` allows that: the program has run out of memory then") }
        if self.asking != Asking::No { return Err(err("this takes more than operations")) }
        let env = self.with(&[w, Local::NAT, Local::NAT, m, Local::NAT, Local::NAT]);
        let x = self.t.term(&Src { x: *e, ..env })?;
        if let Some(held) = self.look(x)? { return Ok(Some(held)) }
        let (words, why) = if let Parts::Plus([a, b]) = parts {
            let ((x, m, p), (y, n, q)) = (self.or_most(a, line)?, self.or_most(b, line)?);
            let words = [self.t.call("first_places", &[x, y])?, self.t.call("second_places", &[x, y])?];
            (words, self.by_words("enough_places", &[x, y, m, n], [p, q])?)
        } else {
            let (x, m, p) = self.or_most(sum, line)?;
            ([x, self.t.call("no_more_places", &[x])?], self.by_words("enough_alone", &[x, m], [p])?)
        };
        let word = self.t.word_type(Width::W64)?;
        let mut xs = vec![];
        for x in words {
            let at = self.value(&self.t.exp(x), word, line)?.at[0];
            xs.push((at, self.placed[at.0]));
        }
        if line.scope.size >= MOST { return self.refuse(x, TOO_LONG) }
        let bits = self.t.call("bits", &[w])?;
        let w = self.width(bits)?.ok_or("`read`: a block of this isn't built yet")?;
        let (value, m, before) = (self.t.name(x)?, self.t.name(m)?, line.scope.clone());
        line.scope = self.grow(&line.scope, Ty::Block(w), x)?;
        line.steps.push(Step::Take { w, xs, value, m, why, before });
        let key = self.key(x)?;
        let held = Held { term: key, at: vec![(line.scope.size - 1, Ty::Block(w))] };
        self.note(key, held.clone());
        Ok(Some(held))
    }

    /// A word that holds the number `m`, or is the largest one. With the number as it was read, and why.
    fn or_most(&mut self, m: Local, line: &mut Line) -> Result<(Local, Local, Reason)> {
        let parts = match self.count_of(m, line)? { Ok(_) => None, Err(sum) => self.parts_of_sum(sum)? };
        let (made, m, why) = match parts {
            Some(Parts::Plus([a, b])) => {
                let ((x, m, p), (y, n, q)) = (self.or_most(a, line)?, self.or_most(b, line)?);
                let (made, add) = (self.t.call("more_places", &[x, y])?, self.t.global("add")?);
                (made, self.t.apply(add, &[m, n])?, self.by_words("holds_more", &[x, y, m, n], [p, q])?)
            }
            Some(parts @ (Parts::Times(times, k, a) | Parts::Timed(times, a, k))) if self.literal(k)?.is_some_and(|k| k > 0) => {
                let first = matches!(parts, Parts::Times(..));
                let ((x, m, p), times) = (self.or_most(a, line)?, self.t.global_id(times)?);
                // `1 <= k`, and that a word holds it.
                let yes = Reason::Is({ let yes = self.small_data()?; self.t.name(yes)? });
                let made = self.t.call("times_places", &[k, x])?;
                (made, self.t.apply(times, &if first { [k, m] } else { [m, k] })?, self.by_words(if first { "holds_times" } else { "holds_timed" }, &[k, x, m], [p, yes.clone(), yes])?)
            }
            // [Self::number] refuses a product, and says why.
            _ => {
                let src = self.t.src(m);
                let found = self.reading(&src, |me| me.number(&src, Some(Width::W64), line))?;
                return Ok((found.x, found.m, self.by_words("holds_exactly", &[found.x, found.m], [found.why])?))
            }
        };
        let word = self.t.word_type(Width::W64)?;
        let held = self.value(&self.t.exp(made), word, line)?;
        Ok((self.held(held.term)?, m, why))
    }

    /// A theorem for these terms, and then for these reasons.
    fn by_words<const N: usize>(&mut self, name: &'static str, terms: &[Local], whys: [Reason; N]) -> Result<Reason> {
        let mut all = vec![];
        for &x in terms { all.push(Reason::Is(self.t.name(x)?)); }
        all.extend(whys);
        Ok(Reason::By(self.t.global(name)?, all.into()))
    }

    /// The same, for a value that is this one by an equation.
    pub(super) fn operation_as(&mut self, rule: &Rule, found: Found, given: Option<(Local, Same)>, line: &mut Line) -> Result<Held> {
        if Some(rule.id) == self.new_block && given.is_none() && let Some(held) = self.new_block(rule, &found, line)? { return Ok(held) }
        let (terms, reasons, places) = self.fill(rule, found, line)?;
        let Does::Op { op, xs, e } = &rule.does else { unreachable!() };
        let env = self.with(&terms);
        let op = self.t.term(&Src { x: *op, ..env.clone() })?;
        let (x, same) = match given { Some((x, same)) => (x, Some(same)), None => (self.t.term(&Src { x: *e, ..env })?, None) };
        let gives = self.t.call("gives", &[op])?;
        let gives = self.type_named(gives)?;
        // What a change gives can be there already, under another name. And what reads a block was read before that changed.
        if let Some(held) = self.look(x)? { return Ok(held) }
        let xs = xs.iter().map(|i| { let at = self.block_at(places[i], gives.is_block(), line)?; Ok((at, self.placed[at.0])) }).collect::<Result<_>>()?;
        let f = self.t.global_id(rule.id)?;
        self.set(op, xs, x, gives, (Reason::By(f, reasons.into()), same), line)
    }

    /// `e == f`, with what `e` needs read first: the type, both sides and the
    /// proof. This leaves a proof in the context that the buffers in scope fit,
    /// which the premises of the rule can need.
    pub(super) fn equation(&mut self, rule: &Rc<Rule>, found: Found, line: &mut Line) -> Result<([Local; 4], Same)> {
        let (found, reasons, _) = self.fill(rule, found, line)?;
        let env = self.t.at(line.scope.env)?;
        let small = self.t.call("Small", &[line.scope.ts, env])?;
        self.t.ctx.push(small);
        let small = self.t.var(0)?;
        let terms = reasons.iter().map(|why| match why {
            // In `ofNat(v.used)` on the other side, `v.used` is spelled as everywhere.
            &Reason::Is(x) if self.is_path(self.t.inside(x)) => self.held(Key::Fun(x)),
            why => self.reason(why, &line.scope, small),
        }).collect::<Result<Vec<_>>>()?;
        let Does::Same { ty, e, f, .. } = rule.does else { unreachable!() };
        if rule.sums() {
            // The rule's own test takes a step for each number here. Only the kernel
            // knows a faster way.
            let mut heavy = None;
            for (i, &sum) in terms[..rule.args.len()].iter().enumerate() {
                if self.weight(sum, 1)? >= 1 << 32 && heavy.is_none() { heavy = Some(self.product_in(found[i]).unwrap_or(found[i])); }
            }
            let can = self.t.id("Sum::can_test");
            for (i, b) in rule.binders.iter().enumerate() {
                let Some(heavy) = heavy else { break };
                let Kind::Test { test, want } = b.kind else { continue };
                let (N::Global(id, _), args) = self.t.el.a.head_args(test) else { continue };
                if id != can { continue }
                let env = self.with(&terms[..i]);
                let args = args.iter().map(|&x| self.t.term(&Src { x, ..env.clone() })).collect::<Result<Vec<_>>>()?;
                let direct = self.t.call("Sum::direct", &args)?;
                let direct = self.t.whnf(direct)?;
                if self.t.el.a.get(direct) != self.t.el.a.get(want) {
                    let heavy = self.t.shift(heavy, 1)?;
                    return self.refuse(heavy, "with several terms on both sides of a test, the factors on each side have to be less than 2 ^ 32 together")
                }
            }
        }
        let env = self.with(&terms);
        let mut out = [ty, e, f, ty];
        for x in &mut out[..3] { *x = self.t.term(&Src { x: *x, ..env.clone() })?; }
        if rule.asks() { out[2] = self.taken_out(out[2])?; }
        if rule.sums() {
            // The proofs in the sums aren't in the numbers.
            out[1] = self.t.global_id(rule.head)?;
            for &total in &rule.args {
                let (_, sum) = self.t.el.a.head_args(total);
                let N::Var(i) = self.t.el.a.get(sum[0]) else { return Err(err("`read`: a rule for sums has something else in it")) };
                let m = self.t.shift(found[found.len() - 1 - i as usize], 1)?;
                out[1] = self.t.apply(out[1], &[m])?;
            }
        }
        let proof = self.t.global_id(rule.id)?;
        out[3] = self.t.apply(proof, &terms)?;
        Ok((out, Same { rule: rule.clone(), reasons: reasons.into() }))
    }

    /// The other side of an equation and its proof, at a later point of the code.
    pub(super) fn same_at(&mut self, same: &Same, s: &Scope, small: Local) -> Result<(Local, Local)> {
        let terms = same.reasons.iter().map(|why| self.reason(why, s, small)).collect::<Result<Vec<_>>>()?;
        let Does::Same { f, .. } = same.rule.does else { unreachable!() };
        let env = self.with(&terms);
        let y = self.t.term(&Src { x: f, ..env })?;
        let proof = self.t.global_id(same.rule.id)?;
        Ok((y, self.t.apply(proof, &terms)?))
    }

    /// Whether a reason is about nothing but the first `level` entries of the context.
    pub(super) fn is_within(&self, why: &Reason, level: usize) -> bool {
        match why {
            Reason::Is(x) | Reason::Small(_, _, x) => x.level <= level,
            Reason::By(_, whys) => whys.iter().all(|why| self.is_within(why, level)),
            Reason::Of(f, whys) => f.level <= level && whys.iter().all(|why| self.is_within(why, level)),
        }
    }

    // Numbers.

    /// The width of the word that already holds a number, if one does.
    fn natural(&mut self, m: &Src) -> Result<Option<Width>> {
        let x = self.t.term(m)?;
        let mut x = x;
        for _ in 0..8 {
            if self.is_one_less(x) { return Ok(Some(Width::W64)) }
            let (N::Global(id, _), args) = self.t.el.a.head_args(x) else { break };
            if id == self.to_nat { return self.width(args[0]) }
            if holds_numbers(&self.rules, id) { return Ok(Some(Width::W64)) }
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

    /// Whether this is how the elaborator writes `n - 1`: a match that gives 0 for 0,
    /// and the number before any other.
    pub(super) fn is_one_less(&self, x: Local) -> bool {
        let N::ElimNat(_, zero, next, _) = self.t.el.a.get(x) else { return false };
        let N::Lam(_, next) = self.t.el.a.get(next) else { return false };
        let N::Lam(_, next) = self.t.el.a.get(next) else { return false };
        matches!(self.t.el.a.get(zero), N::Zero | N::Lit(0)) && self.t.el.a.get(next) == N::Var(1)
    }

    /// Find or make a word that holds the number `m`.
    pub(super) fn number(&mut self, m: &Src, want: Option<Width>, line: &mut Line) -> Result<Number> {
        let x = self.t.term(m)?;
        let have = match self.count_of(x, line)? { Ok(have) => have, Err(x) => { let m = if x == self.t.term(m)? { m.clone() } else { self.t.src(x) }; self.plain_number(&m, x, want, line)? } };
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

    /// The same for a number that isn't one of a struct.
    fn plain_number(&mut self, m: &Src, x: Local, want: Option<Width>, line: &mut Line) -> Result<Number> {
        // Reading further would open the sum or the product, down to the bits of a word.
        match self.parts_of_sum(x)? {
            Some(Parts::Product) => return self.refuse(x, "a product of two numbers that are only known when the program runs can be larger than every word. Multiply words, and use `toNat` for what is said about them"),
            Some(_) => return self.refuse(x, "a sum of numbers that are only known when the program runs can be larger than every word. Add words, and use `toNat` for what is said about them"),
            None => {}
        }
        // A number without variables, such as `2^64` or the length of a table, is counted at once. Opened step by step, it could
        // be so many ones.
        let counted = if self.t.el.a.is_closed(x) { self.counted_up(x)? } else { None };
        let view = match counted {
            Some(None) => return self.refuse(x, "no word holds this number"),
            Some(Some(_)) => View::Number(x),
            None => self.view(Exp { head: m.clone(), args: vec![] }, line)?,
        };
        Ok(match view {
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
                // The word is made of the number itself. The kernel counts again that it is `m`.
                let counted = self.t.put(N::Lit(n))?;
                let (x, why) = self.holds("Form::limit", &[width, counted, yes])?;
                let held = self.constant_of(x, Ty::Word(w), line)?;
                return Ok(Number { m, x, width: w, at: held.at[0].0, why: Reason::Is(self.t.name(why)?) })
            }
            _ => {
                let x = self.t.term(m)?;
                if let Some(of) = self.counted_in(x) {
                    // The state of a loop, and a pair that somebody wrote.
                    if of == "Pair" { return self.refuse(x, "a loop changes this number, or it comes in a pair, and nothing says how large it gets. Take a word for it, such as `let mut i: u64 := 0`, or let `for i in n` count") }
                    return self.refuse(x, &format!("nothing in `{of}` says how large this number is. If the struct has a proof of it, such as `n <= xs.len()`, a word holds the number"))
                }
                return self.refuse(x, "no word holds this number, and there is no form for it. Compute with words, and use `toNat` for what is said about them")
            }
        })
    }

    /// The functions `+`, `*` and `toNat`.
    pub(super) fn sums_and_words(&self) -> [Option<u32>; 3] {
        let laws = self.t.el.state().omega.as_ref();
        [laws.map(|laws| laws.add), laws.map(|laws| laws.mul), Some(self.to_nat)]
    }

    /// How a number is written, if it is a sum or a product. It isn't a constant itself,
    /// and no word holds it as it is.
    fn parts_of_sum(&mut self, m: Local) -> Result<Option<Parts>> {
        let sums @ [plus, times, _] = self.sums_and_words();
        let rules = &self.rules;
        let stop = |id: u32| sums.contains(&Some(id)) || holds_numbers(rules, id);
        let open = self.t.el.a.expose(self.t.el.module, m, &stop, self.t.d)?;
        let open = self.t.copy(open)?;
        let parts = match self.t.el.a.head_args(open) {
            (N::Global(id, _), args) if Some(id) == plus && args.len() == 2 => Parts::Plus([args[0], args[1]]),
            (N::Succ(m), _) => Parts::Plus([self.t.put(N::Lit(1))?, m]),
            (N::Global(id, _), args) if Some(id) == times && args.len() == 2 => {
                let [a, b] = args[..] else { unreachable!() };
                if self.is_known(a)? { Parts::Times(id, a, b) } else if self.is_known(b)? { Parts::Timed(id, a, b) } else { Parts::Product }
            }
            _ => return Ok(None),
        };
        Ok(if self.is_known(m)? { None } else { Some(parts) })
    }

    /// Whether a number is known now. Then it stays one number, however it is
    /// worked out.
    pub(super) fn is_known(&mut self, m: Local) -> Result<bool> { Ok(self.t.el.a.is_closed(m) && self.literal(m)?.is_some()) }

    /// The sum that a number is written as, and the number. Its constants, each `k`
    /// times, are added to `known`.
    fn sum(&mut self, m: Local, k: u64, known: &mut u64, line: &mut Line) -> Result<(Reason, Local)> {
        match self.parts_of_sum(m)? {
            Some(Parts::Plus([a, b])) => {
                let ((a, m), (b, n)) = (self.sum(a, k, known, line)?, self.sum(b, k, known, line)?);
                let f = self.t.global("Sum::plus")?;
                let plus = self.t.global("add")?;
                return Ok((Reason::By(f, vec![a, b].into()), self.t.apply(plus, &[m, n])?))
            }
            Some(parts @ (Parts::Times(times, j, a) | Parts::Timed(times, a, j))) => {
                let Some(n) = self.literal(j)? else { unreachable!() };
                let Some(k) = k.checked_mul(n) else { return self.refuse(m, "this factor doesn't fit in 64 bits") };
                let (a, m) = self.sum(a, k, known, line)?;
                let (times, j) = (self.t.global_id(times)?, self.t.put(N::Lit(n))?);
                let why = Reason::Is(self.t.name(j)?);
                return Ok(if matches!(parts, Parts::Times(..)) {
                    (Reason::By(self.t.global("Sum::times")?, vec![why, a].into()), self.t.apply(times, &[j, m])?)
                } else {
                    (Reason::By(self.t.global("Sum::timed")?, vec![a, why].into()), self.t.apply(times, &[m, j])?)
                })
            }
            // [Self::number] refuses this product, and says why.
            Some(Parts::Product) | None => {}
        }
        if let Some(n) = self.literal(m)? {
            *known = match n.checked_mul(k).and_then(|n| known.checked_add(n)) { Some(k) => k, None => return self.refuse(m, "with the other constants here, this number doesn't fit in 64 bits") };
            let (f, m) = (self.t.global("Sum::number")?, self.t.put(N::Lit(n))?);
            return Ok((Reason::By(f, vec![Reason::Is(self.t.name(m)?)].into()), m))
        }
        let src = self.t.src(m);
        let held = self.reading(&src, |me| me.number(&src, Some(Width::W64), line))?;
        let f = self.t.global("Sum::word")?;
        let (x, n) = (self.t.name(held.x)?, self.t.name(held.m)?);
        Ok((Reason::By(f, vec![Reason::Is(x), Reason::Is(n), held.why].into()), held.m))
    }

    /// What the factors of the words in a sum come to, each `k` times.
    fn weight(&mut self, sum: Local, k: u64) -> Result<u64> {
        let (N::Global(id, _), args) = self.t.el.a.head_args(sum) else { return Err(err("`read`: a sum isn't written out")) };
        Ok(if id == self.t.id("Sum::plus") {
            self.weight(args[0], k)?.saturating_add(self.weight(args[1], k)?)
        } else if id == self.t.id("Sum::times") || id == self.t.id("Sum::timed") {
            let (j, a) = if id == self.t.id("Sum::times") { (args[0], args[1]) } else { (args[1], args[0]) };
            let j = self.literal(j)?.unwrap_or(u64::MAX);
            self.weight(a, k.saturating_mul(j))?
        } else if id == self.t.id("Sum::word") { k } else { 0 })
    }

    /// The first product in a sum.
    fn product_in(&mut self, m: Local) -> Option<Local> {
        let times = self.t.el.state().omega.as_ref().map(|laws| laws.mul);
        let (h, args) = self.t.el.a.head_args(m);
        if matches!(h, N::Global(id, _) if Some(id) == times) { Some(m) } else { args.into_iter().find_map(|x| self.product_in(x)) }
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
            Reason::Of(f, args) => {
                let args = args.iter().map(|a| self.reason(a, s, small)).collect::<Result<Vec<_>>>()?;
                let f = self.t.at(*f)?;
                self.t.apply(f, &args)
            }
        }
    }
}
