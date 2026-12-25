//! `by through` proves that a program does the same with a `RawVec` in the place of each `Vec`:
//! `main_with_room(…) = main(…)`. The two have the same text, so their terms have the same shape,
//! and this goes over both side by side.
//!
//! A `Vec` is a function of the `RawVec` that stands for it, `v.view()`. So for every type there
//! is a function from what the one program has to what the other has: `view` for the vector, the
//! two parts for a pair, and so on. Everything that is proved here is one equation of the form
//! `seen(raw) = plain`, and it is put together from those about the parts. Nothing is rewritten.
//!
//! The theorems are in `lib/std/memory/vec/raw.hthr` and `through.hthr`: one for each method of the
//! vector, and one for each form of a loop. docs/native/push-to-memory.md, "Vec in the source".
use super::*;
use crate::solve::Node as N;
use heather_k1::hash::{HashMap, HashSet};

const RAW: &str = "std::memory::vec::raw";
const VEC: &str = "std::memory::vec";
const THROUGH: &str = "std::memory::vec::through";
const LOOP: &str = "std::core::loop";
const RANGE: &str = "std::core::range";
const PAIR: &str = "std::core::pair";
const LOGIC: &str = "std::core::logic";
const OPTION: &str = "std::core::option";
const RESULT: &str = "std::core::result";
const BOOL: (&str, &str) = ("std::core::bool", "Bool");

/// The methods of the vector, each with the theorem about it.
const METHODS: &[(&str, &str)] = &[("RawVec::with_room", "RawVec::with_room_seen"), ("RawVec::len", "RawVec::len_seen"), ("RawVec::at", "RawVec::same_item"), ("RawVec::get", "RawVec::get_seen"),
    ("RawVec::set", "RawVec::set_seen"), ("RawVec::push", "RawVec::push_seen"), ("RawVec::pop", "RawVec::pop_seen"), ("RawVec::extend", "RawVec::extend_seen"),
    ("RawVec::truncate", "RawVec::truncate_seen"), ("RawVec::clear", "RawVec::clear_seen"), ("RawVec::reserve", "RawVec::reserve_seen")];

/// The forms that a loop can have, with the theorem for each.
const LOOPS: &[(&str, &str, &str)] = &[(LOOP, "Loop::each", "Loop::each_from"), (LOOP, "Loop::each_until", "Loop::each_until_from"), (LOOP, "Loop::count", "Loop::count_from"),
    (LOOP, "Loop::count_until", "Loop::count_until_from"), (RANGE, "Loop::count_by", "Loop::count_by_from"), (RANGE, "Loop::count_by_until", "Loop::count_by_until_from"),
    ("std::core::source", "Source::until", "Source::until_from"), (LOOP, "Loop::repeat", "Loop::repeat_from"),
    (LOOP, "Loop::repeat_until", "Loop::repeat_until_seen")];

impl crate::Module {
    /// What `through` takes from the library, for a driver that loads on demand.
    pub fn through_names() -> impl Iterator<Item = String> {
        METHODS.iter().flat_map(|m| [m.0, m.1]).chain(["RawVec", "RawVec::view"]).map(|name| format!("{RAW}::{name}"))
            .chain(LOOPS.iter().flat_map(|l| [format!("{}::{}", l.0, l.1), format!("{THROUGH}::{}", l.2)]))
            .chain(["Leaving::through", "Condition::choose_through", "Bool::split_through", "Lower::seen", "Lower::same"].map(|name| format!("{THROUGH}::{name}")))
            .chain(["Pair", "Pair::mk"].map(|name| format!("{PAIR}::{name}")))
            .chain([format!("{VEC}::Vec"), format!("{VEC}::Vec::mk"), format!("{}::{}", BOOL.0, BOOL.1), format!("{LOGIC}::And"), format!("{LOGIC}::Or")])
            .chain([(OPTION, "Option"), (RESULT, "Result")].into_iter().flat_map(|(home, of)| [format!("{home}::{of}"), format!("{home}::{of}::map")]))
            .chain(["Loop::run", "Leaving", "Lower", "Condition::choose"].map(|name| format!("{LOOP}::{name}")))
    }
}

/// A term under construction, and its type.
type Typed = (Local, Local);

impl Elab<'_, '_> {
    pub(super) fn through_programs(&mut self, args: &[Node<Arg>], goal: Local, d: usize) -> Result<Local> {
        if let Some(a) = args.first() { return Err(err("`through` takes nothing").at(a.span)) }
        self.resolve()?;
        let goal = self.a.whnf(self.module, goal, d)?;
        let N::Id(_, raw, plain) = self.a.get(goal) else { return Err(err("`through` proves that two programs give the same")) };
        self.a.fuel = crate::CERTIFICATE_GAS;
        let proof = Through { el: &mut *self, d, found: vec![Found::default()], partners: HashMap::default(), tidy: HashMap::default(), rows: HashMap::default(), depth: 0 }.same(raw, plain)?;
        let proof = self.a.zonk(proof)?;
        Ok(proof)
    }
}

#[derive(Default)]
struct Found {
    /// Equations that were proved.
    known: HashMap<(Local, Local), Local>,
    /// `Lower<S>(down, s)` is what a round of a `while` with a way out goes on with. This is the one of the other program.
    lowers: HashMap<Local, Local>,
}

struct Through<'e, 'a, 'b> {
    el: &'e mut Elab<'a, 'b>,
    d: usize,
    /// What was found out about the terms here, and before that for each variable less. A term with variables means something else
    /// under other ones, so this goes when they go.
    found: Vec<Found>,
    /// The types of the program that have a second one with room, by that one.
    partners: HashMap<u32, u32>,
    tidy: HashMap<Local, Local>,
    rows: HashMap<Vec<L>, u32>,
    depth: usize,
}

impl Through<'_, '_, '_> {
    fn here(&mut self) -> &mut Found { self.found.last_mut().expect("one for each variable, and one more") }
    fn put(&mut self, x: N) -> Result<Local> { self.el.a.put(x) }
    fn var(&mut self, i: u32) -> Result<Local> { self.put(N::Var(i)) }
    fn shift(&mut self, x: Local, by: u32) -> Result<Local> { self.el.a.shift(x, by) }
    fn call(&mut self, f: Local, args: &[Local]) -> Result<Local> { let y = self.el.a.apply(f, args)?; self.el.a.beta(y) }
    fn type_of(&mut self, x: Local) -> Result<Local> {
        let ty = match self.el.a.get(x) {
            // `neutral_type` is for what a function gives.
            N::Lam(from, body) => { let to = self.under(from, |t| t.type_of(body))?; self.put(N::Pi(from, to))? }
            N::Zero | N::Succ(_) | N::Lit(_) | N::Big(_) => self.put(N::Nat)?,
            N::Refl(ty, x) => self.put(N::Id(ty, x, x))?,
            N::MkSquash(claim, _) => self.put(N::Squash(claim))?,
            N::Triv(l) => self.put(N::Unit(l))?,
            N::Nat | N::Unit(_) | N::Empty(_) | N::Id(..) | N::Pi(..) | N::Squash(_) | N::Sort(_) => { let l = self.el.carrier_level(x, self.d)?; self.put(N::Sort(l))? }
            N::App(..) if matches!(self.el.a.head_of(x), N::Lam(..)) => { let y = self.el.a.beta(x)?; self.type_of(y)? }
            _ => match self.el.neutral_type(x, self.d) {
                Err(e) if e.message == "expected type" => { let shown = self.show(x); return Err(err(format!("`through`: what type has `{shown}`?"))) }
                ty => ty?,
            }
        };
        self.el.a.zonk(ty)
    }
    fn id(&self, home: &str, name: &str) -> Result<u32> { self.el.module.library(home, name).ok_or_else(|| err(format!("`through` needs `{name}` from `{home}`"))) }
    fn is(&self, x: N, home: &str, name: &str) -> bool { matches!(x, N::Global(id, _) if self.el.module.library(home, name) == Some(id)) }
    fn show(&mut self, x: Local) -> String { let n = self.el.ctx.len(); let mut s = self.el.format_local(x, n); if s.len() > 700 { s.truncate((0..=700).rev().find(|&i| s.is_char_boundary(i)).unwrap()); s += " …" } s }

    /// Say what is missing, with both sides.
    fn stuck(&mut self, why: &str, raw: Local, plain: Local) -> Box<Error> {
        let (raw, plain) = (self.show(raw), self.show(plain));
        err(format!("`through`: {why}\n  with room: {raw}\n  as written: {plain}"))
    }

    /// A library constant applied to arguments, whose universes follow from the types.
    fn made(&mut self, home: &str, name: &str, args: &[Local]) -> Result<Local> {
        let id = self.id(home, name)?;
        self.made_of(id, args)
    }

    fn made_of(&mut self, id: u32, args: &[Local]) -> Result<Local> {
        let (mut x, mut ty) = self.el.global(id, None)?;
        for &arg in args {
            let whole = self.el.a.whnf(self.el.module, ty, self.d)?;
            let N::Pi(dom, rest) = self.el.a.get(whole) else { return Err(err("`through`: this takes fewer arguments")) };
            if let Ok(own) = self.type_of(arg) { self.el.a.attempt(self.el.module, own, dom, true)?; }
            x = self.put(N::App(x, arg))?;
            ty = self.el.a.sub(rest, arg)?;
        }
        Ok(x)
    }

    // ## How a value is seen

    /// The function from a value with room to the one of the source, if a value of this type has a
    /// vector in it. A way out of a loop always gets one, since the theorems about loops have it.
    fn seen_by(&mut self, ty: Local) -> Result<Option<Local>> {
        let ty = self.el.a.whnf(self.el.module, ty, self.d)?;
        let (head, args) = self.el.a.head_args(ty);
        if self.is(head, RAW, "RawVec") {
            let v = self.var(0)?;
            let item = self.shift(args[0], 1)?;
            let view = self.made_in(ty, RAW, "RawVec::view", &[item, v])?;
            return self.put(N::Lam(ty, view)).map(Some)
        }
        if self.is(head, PAIR, "Pair") {
            let parts = [self.seen_by(args[0])?, self.seen_by(args[1])?];
            if parts.iter().all(Option::is_none) { return Ok(None) }
            let body = self.under(ty, |t| {
                let p = t.var(0)?;
                let (mut types, mut values) = (vec![], vec![]);
                for (i, by) in parts.iter().enumerate() {
                    let own = [t.shift(args[0], 1)?, t.shift(args[1], 1)?];
                    // The fields of a struct come right after it and its constructor.
                    let field = t.id(PAIR, "Pair")? + 2 + i as u32;
                    let part = t.made_of(field, &[own[0], own[1], p])?;
                    let part = match *by { Some(f) => { let f = t.shift(f, 1)?; t.call(f, &[part])? } None => part };
                    types.push(t.type_of(part)?);
                    values.push(part);
                }
                t.made(PAIR, "Pair::mk", &[types[0], types[1], values[0], values[1]])
            })?;
            return self.put(N::Lam(ty, body)).map(Some)
        }
        if self.is(head, LOOP, "Lower") {
            // If it is the same in both programs, there is nothing to do.
            let own = self.tidy(ty)?;
            let Some(&plain) = self.here().lowers.get(&own) else { return Ok(None) };
            let to = self.el.a.head_args(plain).1;
            let (m, _) = self.function(args[0])?;
            let seen = self.made(THROUGH, "Lower::seen", &[args[0], to[0], args[1], args[2], to[1], to[2], m])?;
            let less = self.next_domain(seen)?;
            let less = self.gets_lower(less)?;
            let body = self.under(ty, |t| { let (seen, less, l) = (t.shift(seen, 1)?, t.shift(less, 1)?, t.var(0)?); t.el.a.apply(seen, &[less, l]) })?;
            return self.put(N::Lam(ty, body)).map(Some)
        }
        if self.is(head, LOOP, "Leaving") {
            let parts = [self.function(args[0])?, self.function(args[1])?];
            let body = self.under(ty, |t| {
                let way = t.var(0)?;
                let from = [t.shift(args[0], 1)?, t.shift(args[1], 1)?];
                let to = [t.shift(parts[0].1, 1)?, t.shift(parts[1].1, 1)?];
                let by = [t.shift(parts[0].0, 1)?, t.shift(parts[1].0, 1)?];
                t.made(THROUGH, "Leaving::through", &[from[0], to[0], from[1], to[1], way, by[0], by[1]])
            })?;
            return self.put(N::Lam(ty, body)).map(Some)
        }
        for (home, of, map) in [(OPTION, "Option", "Option::map"), (RESULT, "Result", "Result::map")] {
            if !self.is(head, home, of) { continue }
            let Some(f) = self.seen_by(args[0])? else { break };
            let to = self.goes_to(f)?;
            let body = self.under(ty, |t| {
                let x = t.var(0)?;
                let mut given = vec![t.shift(args[0], 1)?, t.shift(to, 1)?];
                for &other in &args[1..] { given.push(t.shift(other, 1)?) }
                given.extend([x, t.shift(f, 1)?]);
                t.made(home, map, &given)
            })?;
            return self.put(N::Lam(ty, body)).map(Some)
        }
        if let N::Global(id, _) = head && let Some(&plain) = self.partners.get(&id) { return self.seen_struct(ty, &args, plain).map(Some) }
        // Somewhere else inside of it.
        if self.has_vector(ty)? { let shown = self.show(ty); return Err(err(format!("`through`: a vector inside of `{shown}` isn't supported yet"))) }
        Ok(None)
    }

    fn made_in(&mut self, ty: Local, home: &str, name: &str, args: &[Local]) -> Result<Local> { self.under(ty, |t| t.made(home, name, args)) }

    /// `claim` is `(x: S) → down(x) < down(s) → falls(m(x)) < falls(t)`: if one loop comes nearer to its end, so does the other.
    fn gets_lower(&mut self, claim: Local) -> Result<Local> {
        let claim = self.el.a.whnf(self.el.module, claim, self.d)?;
        let N::Pi(from, rest) = self.el.a.get(claim) else { return Err(err("`through`: this `while` was made in another way")) };
        let body = self.under(from, |t| {
            let rest = t.el.a.whnf(t.el.module, rest, t.d)?;
            let N::Pi(p, q) = t.el.a.get(rest) else { return Err(err("`through`: this `while` was made in another way")) };
            let none = t.put(N::Triv(0))?;
            let q = t.el.a.sub(q, none)?;
            t.moved(p, q, false)
        })?;
        self.put(N::Lam(from, body))
    }

    /// Two that go on with the same state are the same, whatever their proofs are.
    fn of_lower(&mut self, raw: Local, plain: Local, x: Local, y: Local) -> Result<Local> {
        let ty = self.type_of(plain)?;
        let ty = self.el.a.whnf(self.el.module, ty, self.d)?;
        let (of, same, seen) = (self.el.a.head_args(ty).1, self.same(x, y)?, self.see(raw)?);
        self.made(THROUGH, "Lower::same", &[of[0], of[1], of[2], seen, plain, same])
    }

    /// How it is seen, also if that is as it is, and the type of what is seen.
    fn function(&mut self, ty: Local) -> Result<Typed> {
        match self.seen_by(ty)? {
            Some(f) => { let to = self.goes_to(f)?; Ok((f, to)) }
            None => { let v = self.var(0)?; Ok((self.put(N::Lam(ty, v))?, ty)) }
        }
    }

    /// The type of what a function gives, which doesn't depend on its argument.
    fn goes_to(&mut self, f: Local) -> Result<Local> {
        let N::Lam(from, body) = self.el.a.get(f) else { return Err(err("`through`: expected a function")) };
        let to = self.under(from, |t| t.type_of(body))?;
        let none = self.put(N::Triv(0))?;
        self.el.a.sub(to, none)
    }

    fn has_vector(&mut self, x: Local) -> Result<bool> {
        let id = self.id(RAW, "RawVec")?;
        let (mut todo, mut seen) = (vec![x], HashSet::default());
        while let Some(x) = todo.pop() {
            if !seen.insert(x) { continue }
            let node = self.el.a.get(x);
            if matches!(node, N::Global(i, _) if i == id) { return Ok(true) }
            todo.extend(node.children());
        }
        Ok(false)
    }

    fn see(&mut self, x: Local) -> Result<Local> {
        let ty = self.type_of(x)?;
        match self.seen_by(ty)? { Some(f) => self.call(f, &[x]), None => Ok(x) }
    }

    /// Something in the scope of one more variable.
    fn under<T>(&mut self, ty: Local, run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        self.el.ctx.push((None, ty));
        self.found.push(Found::default());
        let out = run(self);
        self.found.pop();
        self.el.ctx.pop();
        out
    }

    // ## Proofs

    fn refl(&mut self, x: Local) -> Result<Local> { let ty = self.type_of(x)?; self.put(N::Refl(ty, x)) }

    /// `a = c` from `p: a = b` and `q: b = c`.
    fn joined(&mut self, ty: Local, [a, b]: [Local; 2], p: Local, q: Local) -> Result<Local> {
        if matches!(self.el.a.get(q), N::Refl(..)) { return Ok(p) }
        let (t1, b1, t2, a2) = (self.shift(ty, 1)?, self.shift(b, 1)?, self.shift(ty, 2)?, self.shift(a, 2)?);
        let (v0, v1) = (self.var(0)?, self.var(1)?);
        let (path, claim) = (self.put(N::Id(t1, b1, v0))?, self.put(N::Id(t2, a2, v1))?);
        let inner = self.put(N::Lam(path, claim))?;
        let motive = self.put(N::Lam(ty, inner))?;
        self.put(N::J(motive, p, q))
    }

    /// `f(x) = f(y)` from `same: x = y`, for `f = λ(_: from) => body`.
    fn applied_to(&mut self, f: Local, to: Local, x: Local, same: Local) -> Result<Local> {
        let N::Lam(from, _) = self.el.a.get(f) else { return Err(err("`through`: expected a function")) };
        let fx = self.call(f, &[x])?;
        let base = self.put(N::Refl(to, fx))?;
        if matches!(self.el.a.get(same), N::Refl(..)) { return Ok(base) }
        let (from1, x1, to2, fx2, f2) = (self.shift(from, 1)?, self.shift(x, 1)?, self.shift(to, 2)?, self.shift(fx, 2)?, self.shift(f, 2)?);
        let (v0, v1) = (self.var(0)?, self.var(1)?);
        let path = self.put(N::Id(from1, x1, v0))?;
        let fy = self.call(f2, &[v1])?;
        let claim = self.put(N::Id(to2, fx2, fy))?;
        let inner = self.put(N::Lam(path, claim))?;
        let motive = self.put(N::Lam(from, inner))?;
        self.put(N::J(motive, base, same))
    }

    /// `x` after the steps that are plain to see, also inside of it: `(a, b).fst` is `a`, and an operator is what its instance says.
    fn tidy(&mut self, x: Local) -> Result<Local> {
        let x = self.el.a.zonk(x)?;
        let x = self.el.opened(x, self.d)?;
        self.tidied(x)
    }

    /// One list for each row of universes, so that equal terms are one term. One that was found out on the way is
    /// written as a variable still.
    fn universes(&mut self, ls: u32) -> Result<u32> {
        let row = self.el.a.levels.args(ls).to_vec().into_iter().map(|l| self.el.a.levels.resolve(l)).collect::<Result<Vec<_>>>()?;
        Ok(*self.rows.entry(row).or_insert(ls))
    }

    fn tidied(&mut self, x: Local) -> Result<Local> {
        if let Some(&y) = self.tidy.get(&x) { return Ok(y) }
        self.el.a.tick(self.d)?;
        let node = self.el.a.get(x);
        let new = match node {
            N::Global(id, ls) if ls != 0 => N::Global(id, self.universes(ls)?),
            N::Rec(id, ls) if ls != 0 => N::Rec(id, self.universes(ls)?),
            node => node.map(|y, _| self.tidied(y))?,
        };
        // A number has one form.
        let new = match new {
            N::Lit(0) => N::Zero,
            N::Succ(n) => match self.el.a.get(n) { N::Zero => N::Lit(1), N::Lit(n) if n < 1 << 16 => N::Lit(n + 1), _ => new },
            _ => new,
        };
        let mut y = if new == node { x } else { self.put(new)? };
        let next = match self.el.a.head_args(y) {
            // `n - 1` is a recursion on the 1 in some places, and is written out in others.
            (N::ElimNat(m, base, step, count), args) if let N::Lit(count @ 1..=8) = self.el.a.get(count) => {
                let before = self.put(N::Lit(count - 1))?;
                let so_far = self.put(N::ElimNat(m, base, step, before))?;
                Some(self.el.a.apply(step, &[&[before, so_far][..], &args].concat())?)
            }
            _ => self.el.a.plain_step(self.el.module, y, self.d)?,
        };
        if let Some(next) = next { y = self.tidied(next)?; }
        self.tidy.insert(x, y);
        Ok(y)
    }

    /// A proof that `raw`, as it is seen, is `plain`.
    fn same(&mut self, raw: Local, plain: Local) -> Result<Local> {
        let (raw, plain) = (self.tidy(raw)?, self.tidy(plain)?);
        let key = (raw, plain);
        if let Some(&proof) = self.here().known.get(&key) { return Ok(proof) }
        self.depth += 1;
        if self.depth > 400 { return Err(self.stuck("this goes too deep", raw, plain)) }
        let proof = self.find(raw, plain)?;
        self.depth -= 1;
        self.here().known.insert(key, proof);
        Ok(proof)
    }

    // ## Types of the program

    /// Note which types stand for which: they have the same name in the two programs.
    fn pair_types(&mut self, raw: Local, plain: Local) -> Result<()> {
        if raw == plain { return Ok(()) }
        let (raw, plain) = (self.el.a.whnf(self.el.module, raw, self.d)?, self.el.a.whnf(self.el.module, plain, self.d)?);
        let ((one, a), (other, b)) = (self.el.a.head_args(raw), self.el.a.head_args(plain));
        if self.is(one, LOOP, "Lower") && self.is(other, LOOP, "Lower") {
            let raw = self.tidy(raw)?;
            self.here().lowers.insert(raw, plain);
        }
        if let (N::Global(i, _), N::Global(j, _)) = (one, other) { self.pair(i, j); }
        for (x, y) in a.into_iter().zip(b) { self.pair_types(x, y)?; }
        Ok(())
    }

    /// Whether two types are the same one, or have the same name in the two programs.
    fn pair(&mut self, raw: u32, plain: u32) -> bool {
        if raw == plain || self.partners.get(&raw) == Some(&plain) { return true }
        let module = self.el.module;
        let last = |id: u32| module.declared_name(id).and_then(|name| name.rsplit("::").next());
        let (Some(f), Some(g)) = (module.families.get(&raw), module.families.get(&plain)) else { return false };
        let same = f.ctors.len() == g.ctors.len() && f.ctors.iter().zip(&g.ctors).all(|(c, d)| c.name == d.name && c.fields == d.fields) && last(raw).is_some() && last(raw) == last(plain);
        if same { self.partners.insert(raw, plain); }
        same
    }

    /// The same declaration, or the one that belongs to the other type of the same name.
    fn alike(&mut self, i: u32, j: u32) -> bool {
        let module = self.el.module;
        let whose = |id: u32| module.built_by(id).or_else(|| module.observations.get(&id).map(|o| o.0)).or_else(|| module.recursors.get(&id).copied());
        i == j || matches!((whose(i), whose(j)), (Some(f), Some(g)) if i - f == j - g && self.pair(f, g))
    }

    /// A struct of the program: the other one, from the fields as they are seen. A field can be a proof about others.
    fn seen_struct(&mut self, ty: Local, args: &[Local], plain: u32) -> Result<Local> {
        let N::Global(raw, _) = self.el.a.head_of(ty) else { unreachable!() };
        let fields = self.el.module.families[&raw].projections.len();
        if self.el.module.families[&raw].constructor_count() != 1 || !self.el.module.families[&raw].eta { let shown = self.show(ty); return Err(err(format!("`through`: a type with cases, `{shown}`, isn't supported yet"))) }
        for &x in args { if self.has_vector(x)? { let shown = self.show(ty); return Err(err(format!("`through`: `{shown}` isn't supported yet, since a vector is in its parameters"))) } }
        let body = self.under(ty, |t| {
            let whole = t.var(0)?;
            let args = args.iter().map(|&x| t.shift(x, 1)).collect::<Result<Vec<_>>>()?;
            let mut made = t.made_of(plain + 1, &args)?;
            for i in 0..fields {
                let field = t.made_of(raw + 2 + i as u32, &[&args[..], &[whole]].concat())?;
                let (own, next) = (t.type_of(field)?, t.type_of(made)?);
                let wanted = t.el.a.function(t.el.module, next, t.d)?.0;
                let (own, wanted) = (t.tidy(own)?, t.tidy(wanted)?);
                t.pair_types(own, wanted)?;
                let field = if own == wanted { field } else if let Some(f) = t.seen_by(own)? { t.call(f, &[field])? } else {
                    let f = t.moved(own, wanted, false)?;
                    t.call(f, &[field])?
                };
                made = t.put(N::App(made, field))?;
            }
            Ok(made)
        })?;
        self.put(N::Lam(ty, body))
    }

    fn find(&mut self, raw: Local, plain: Local) -> Result<Local> {
        // What a theorem says about a vector it says about its `view`.
        if let (f, args) = self.el.a.head_args(raw) && self.is(f, RAW, "RawVec::view") { return self.same(args[1], plain) }
        let types = [self.type_of(raw)?, self.type_of(plain)?];
        self.pair_types(types[0], types[1])?;
        let seen = self.see(raw)?;
        let seen = self.tidy(seen)?;
        if seen == plain { return self.refl(plain) }
        let ((one, a), (other, b)) = (self.el.a.head_args(raw), self.el.a.head_args(plain));
        if let N::Global(id, _) = one && let Some(&(_, law)) = METHODS.iter().find(|m| self.el.module.library(RAW, m.0) == Some(id)) { return self.by_law(law, seen, plain) }
        if self.is(one, LOOP, "Loop::run") && self.is(other, LOOP, "Loop::run") && a.len() == 4 && b.len() == 4 { return self.of_loops(&a, &b, raw, plain) }
        if self.is(one, LOOP, "Condition::choose") && self.is(other, LOOP, "Condition::choose") && a.len() == 5 && b.len() == 5 { return self.of_test(&a, &b) }
        match (one, other) {
            (N::Rec(i, _), N::Rec(j, _)) if self.alike(i, j) && a.len() == b.len() => return self.of_cases(raw, plain, seen),
            (N::Global(i, _), N::Global(j, _)) if self.alike(i, j) && a.len() == b.len() => {
                if let Some(family) = self.el.module.built_by(i) {
                    if self.el.module.library(LOOP, "Lower") == Some(family) { return self.of_lower(raw, plain, a[3], b[3]) }
                    return self.of_parts(i, &a, &b, plain)
                }
                if let Some(&(of, _)) = self.el.module.observations.get(&i) && a.len() == self.el.module.families[&of].params.len() + 1 {
                    // A field of something.
                    let (whole, all) = (a[a.len() - 1], b[b.len() - 1]);
                    let ty = self.type_of(all)?;
                    let field = self.under(ty, |t| { let v = t.var(0)?; let f = t.shift(plain, 1)?; let N::App(f, _) = t.el.a.get(f) else { unreachable!() }; t.put(N::App(f, v)) })?;
                    let f = self.put(N::Lam(ty, field))?;
                    let (from, to) = (self.see(whole)?, self.type_of(plain)?);
                    let same = self.same(whole, all)?;
                    return self.applied_to(f, to, from, same)
                }
            }
            _ => {}
        }
        // The items of a vector that was seen, and here they weren't taken out of a `Vec`. So put them into one.
        if let N::Global(id, _) = one && self.el.module.observations.get(&id).is_some_and(|o| Some(o.0) == self.el.module.library(VEC, "Vec")) && self.is(self.el.a.head_of(a[a.len() - 1]), RAW, "RawVec::view") {
            let vec = self.made(VEC, "Vec::mk", &[a[0], plain])?;
            let ty = self.type_of(vec)?;
            let f = self.under(ty, |t| { let v = t.var(0)?; let f = t.shift(raw, 1)?; let N::App(f, _) = t.el.a.get(f) else { unreachable!() }; t.put(N::App(f, v)) })?;
            let (f, to) = (self.put(N::Lam(ty, f))?, self.type_of(plain)?);
            let same = self.same(a[a.len() - 1], vec)?;
            return self.applied_to(f, to, a[a.len() - 1], same)
        }
        let depth = self.depth;
        if let Some(proof) = self.of_places(raw, plain, seen)? { return Ok(proof) }
        self.depth = depth;
        // A vector without items, for example.
        if seen != raw && self.el.a.equal_within(self.el.module, seen, plain) { return self.refl(plain) }
        // What is called has the same text on both sides.
        let next = [self.el.a.next_form(self.el.module, raw, self.d)?, self.el.a.next_form(self.el.module, plain, self.d)?];
        match next {
            [Some(x), Some(y)] => return self.same(x, y),
            [Some(x), None] => return self.same(x, plain),
            [None, Some(y)] => return self.same(raw, y),
            [None, None] => {}
        }
        Err(self.stuck("these don't go together", raw, plain))
    }

    /// By a theorem of the library, whose equations are about what the call was given.
    fn by_law(&mut self, law: &str, seen: Local, plain: Local) -> Result<Local> {
        let id = self.id(RAW, law)?;
        let (head, mut ty) = self.el.global(id, None)?;
        let mut holes = vec![];
        while let N::Pi(dom, rest) = self.el.a.get(ty) {
            let hole = self.el.a.fresh(self.el.ctx, dom)?;
            holes.push((hole, dom));
            ty = self.el.a.sub(rest, hole)?;
        }
        let to = self.type_of(plain)?;
        let goal = self.put(N::Id(to, seen, plain))?;
        if let Err(e) = self.el.a.attempt(self.el.module, ty, goal, true) {
            if e.is_resource_error() { return Err(e) }
            return Err(self.stuck(&format!("`{law}` isn't about this"), seen, plain))
        }
        let mut args = vec![];
        for (hole, dom) in holes {
            let value = if self.el.a.is_solved(hole) { self.el.a.zonk(hole)? } else {
                let dom = self.el.a.zonk(dom)?;
                let N::Id(_, l, r) = self.el.a.get(dom) else { return Err(self.stuck(&format!("`{law}` needs something that isn't an equation"), dom, plain)) };
                let proof = self.same(l, r)?;
                self.el.a.attempt(self.el.module, hole, proof, false)?;
                proof
            };
            args.push(value);
        }
        self.el.a.apply(head, &args)
    }

    /// A constructor on both sides.
    fn of_parts(&mut self, ctor: u32, a: &[Local], b: &[Local], plain: Local) -> Result<Local> {
        let family = self.el.module.built_by(ctor).unwrap();
        let params = self.el.module.families[&family].params.len();
        let (to, mut pairs) = (self.type_of(plain)?, vec![]);
        for (&x, &y) in a[params..].iter().zip(&b[params..]) {
            // The type of one field can say something about another.
            let ty = self.type_of(x)?;
            if x != y && self.is_claim(ty)? { return Err(self.stuck("a struct with a proof about its vector isn't supported yet", x, y)) }
            let from = self.see(x)?;
            let from = self.tidy(from)?;
            let same = self.same(x, y)?;
            pairs.push((from, y, same));
        }
        let (mut f, mut n) = (plain, b.len());
        while n > params { let N::App(g, _) = self.el.a.get(f) else { unreachable!() }; (f, n) = (g, n - 1); }
        self.one_by_one(to, &pairs, |t, xs| { let f = t.shift(f, 1)?; t.el.a.apply(f, xs) })
    }

    /// `f(x1, …) = f(y1, …)` from `xi = yi`, one after the other. `f` gets its arguments in a scope with one more variable.
    fn one_by_one(&mut self, to: Local, pairs: &[(Local, Local, Local)], f: impl Fn(&mut Self, &[Local]) -> Result<Local>) -> Result<Local> {
        let mut proof: Option<(Local, Local)> = None;
        let (none, mut whole) = (self.put(N::Triv(0))?, None);
        for (k, &(x, _, same)) in pairs.iter().enumerate() {
            if whole.is_some() && matches!(self.el.a.get(same), N::Refl(..)) { continue }
            let mut args = vec![];
            for (j, &(from, y, _)) in pairs.iter().enumerate() { args.push(if j == k { self.var(0)? } else { self.shift(if j < k { y } else { from }, 1)? }); }
            let ty = self.type_of(x)?;
            let body = self.under(ty, |t| f(t, &args))?;
            let function = self.put(N::Lam(ty, body))?;
            let step = self.applied_to(function, to, x, same)?;
            let start = self.call(function, &[x])?;
            proof = Some(match proof { None => (step, start), Some((p, first)) => (self.joined(to, [first, start], p, step)?, first) });
            whole = Some(start);
        }
        match proof {
            Some((p, _)) => Ok(p),
            None => { let x = f(self, &[])?; let x = self.el.a.sub(x, none)?; self.put(N::Refl(to, x)) }
        }
    }

    /// The same function of values that are the same, such as `now + all[i]`. None if it isn't.
    fn of_places(&mut self, raw: Local, plain: Local, seen: Local) -> Result<Option<Local>> {
        if seen != raw { return Ok(None) }
        let mut leaves = vec![];
        let Some(tree) = self.apart(raw, plain, &mut leaves, true)? else { return Ok(None) };
        if matches!(tree, Tree::Leaf(_)) { return Ok(None) }
        let mut pairs = vec![];
        for (x, y) in leaves {
            let from = self.see(x)?;
            let from = self.tidy(from)?;
            pairs.push((from, y, self.same(x, y)?));
        }
        let to = self.type_of(plain)?;
        self.one_by_one(to, &pairs, |t, xs| t.grown(&tree, xs)).map(Some)
    }

    /// Where two terms differ. Something that a vector goes into is a place of its own, since only a theorem says that it is the same.
    fn apart(&mut self, raw: Local, plain: Local, leaves: &mut Vec<(Local, Local)>, top: bool) -> Result<Option<Tree>> {
        if raw == plain { return Ok(Some(Tree::Same(raw))) }
        let ((one, a), (other, b)) = (self.el.a.head_args(raw), self.el.a.head_args(plain));
        let alike = match (one, other) { (N::Global(i, _), N::Global(j, _)) | (N::Rec(i, _), N::Rec(j, _)) => self.alike(i, j), (x, y) => x == y } && a.len() == b.len() && !a.is_empty();
        let mut inside = alike;
        if alike {
            for (&x, &y) in a.iter().zip(&b) {
                if x == y { continue }
                let ty = self.type_of(x)?;
                let ty = self.el.a.whnf(self.el.module, ty, self.d)?;
                let whole = match self.el.a.get(ty) { N::Sort(_) => !self.is_claim(x)?, N::Pi(..) => true, _ => self.seen_by(ty)?.is_some() };
                if whole { inside = false; break }
            }
        }
        // `n - 1` is a recursion on `n`, and no call.
        let (x, y) = (self.el.a.get(raw), self.el.a.get(plain));
        if !matches!(x, N::App(..) | N::Global(..) | N::Rec(..) | N::Var(_) | N::Meta(_)) && x.tag() == y.tag() && x.level() == y.level() && x.children().next().is_some() {
            let mut depths = vec![];
            x.map(|a, binds| { depths.push(binds); Ok(a) })?;
            if !x.children().zip(y.children()).zip(&depths).any(|((a, b), &binds)| binds > 0 && a != b) {
                let mut parts = vec![];
                for (a, b) in x.children().zip(y.children()) { let Some(t) = self.apart(a, b, leaves, false)? else { return Ok(None) }; parts.push(t); }
                return Ok(Some(Tree::Inside(plain, parts)))
            }
        }
        if !inside {
            if top { return Ok(None) }
            leaves.push((raw, plain));
            return Ok(Some(Tree::Leaf(leaves.len() - 1)))
        }
        let mut f = plain;
        while let N::App(g, _) = self.el.a.get(f) { f = g; }
        let mut parts = vec![];
        for (&x, &y) in a.iter().zip(&b) { let Some(t) = self.apart(x, y, leaves, false)? else { return Ok(None) }; parts.push(t); }
        Ok(Some(Tree::Apply(f, parts)))
    }

    /// Whether a type is a claim, such as `0 < j ∧ j < v.len()`, and not one of values.
    fn is_claim(&mut self, ty: Local) -> Result<bool> {
        if ["And", "Or"].iter().any(|name| self.is(self.el.a.head_of(ty), LOGIC, name)) {
            for x in self.el.a.head_args(ty).1 { if !self.is_claim(x)? { return Ok(false) } }
            return Ok(true)
        }
        // An order is a recursion that gives a claim, and doesn't compute any further on a variable.
        let ty = self.el.a.whnf(self.el.module, ty, self.d)?;
        Ok(match self.el.a.head_of(ty) { N::Global(id, _) => !self.el.module.families.contains_key(&id), N::Nat | N::Sort(_) | N::Unit(_) => false, N::Pi(_, to) => self.is_claim(to)?, _ => true })
    }

    /// The term with these at its places, in a scope with one more variable.
    fn grown(&mut self, tree: &Tree, xs: &[Local]) -> Result<Local> {
        match tree {
            Tree::Same(x) => self.shift(*x, 1),
            Tree::Leaf(i) => Ok(xs[*i]),
            Tree::Inside(x, parts) => {
                // What is under a binder is the same in both.
                let whole = self.shift(*x, 1)?;
                let mut parts = parts.iter();
                let node = self.el.a.get(whole).map(|child, _| match parts.next().unwrap() { Tree::Same(_) => Ok(child), part => self.grown(part, xs) })?;
                self.put(node)
            }
            Tree::Apply(f, parts) => {
                let args = parts.iter().map(|p| self.grown(p, xs)).collect::<Result<Vec<_>>>()?;
                let f = self.shift(*f, 1)?;
                self.el.a.apply(f, &args)
            }
        }
    }

    /// A `match`, or an `if`: on something that is seen as `x`, and then each arm.
    fn of_cases(&mut self, raw: Local, plain: Local, seen: Local) -> Result<Local> {
        let ((N::Rec(rec, ls), a), (N::Rec(_, _), b)) = (self.el.a.head_args(raw), self.el.a.head_args(plain)) else { unreachable!() };
        let family = self.el.module.recursors[&rec];
        let (params, arms, at) = { let f = &self.el.module.families[&family]; (f.params.len(), f.constructor_count(), crate::solve::Arena::major(self.el.module, rec)) };
        // An `if` whose arms know what the test has found: a choice on its bit, applied to the proof that it is that bit.
        if at.is_some_and(|at| at + 2 == a.len()) && self.el.module.library(BOOL.0, BOOL.1) == Some(family) { return self.of_split(&a, &b, raw) }
        let Some(at) = at.filter(|&at| at + 1 == a.len()) else { return Err(self.stuck("a `match` that gives a function", raw, plain)) };
        if self.el.module.families[&family].recursive() { return Err(self.stuck("a function that calls itself", raw, plain)) }
        let (on, plain_on) = (a[at], b[at]);
        let (on_ty, to, plain_ty) = (self.type_of(on)?, self.type_of(plain)?, self.type_of(plain_on)?);
        self.pair_types(on_ty, plain_ty)?;
        let level = self.el.carrier_level(to, self.d)?;
        let (raw_f, plain_f) = { let N::App(f, _) = self.el.a.get(raw) else { unreachable!() }; let N::App(g, _) = self.el.a.get(plain) else { unreachable!() }; (f, g) };
        // For anything that can be matched on.
        let motive = self.under(on_ty, |t| {
            let v = t.var(0)?;
            let f = t.shift(raw_f, 1)?;
            let l = t.put(N::App(f, v))?;
            let own = [t.shift(on_ty, 1)?, t.shift(plain_ty, 1)?, t.type_of(l)?, t.shift(to, 1)?];
            t.pair_types(own[0], own[1])?;
            t.pair_types(own[2], own[3])?;
            let l = t.see(l)?;
            let (g, x) = (t.shift(plain_f, 1)?, t.see(v)?);
            let r = t.put(N::App(g, x))?;
            let to = t.shift(to, 1)?;
            t.put(N::Id(to, l, r))
        })?;
        let motive = self.put(N::Lam(on_ty, motive))?;
        let ls = { let ls = self.el.a.levels.args(ls).to_vec(); let n = ls.len(); self.el.a.levels.list(ls[..n - 1].to_vec())? };
        let head = self.el.a.levels.rec(rec, ls, level)?;
        let head = self.put(head)?;
        let mut proof = self.el.a.apply(head, &a[..params])?;
        proof = self.put(N::App(proof, motive))?;
        for k in 0..arms {
            let ty = self.type_of(proof)?;
            let (dom, _) = self.el.a.function(self.el.module, ty, self.d)?;
            let arm = self.arm(dom, a[params + 1 + k], b[params + 1 + k])?;
            proof = self.put(N::App(proof, arm))?;
        }
        proof = self.put(N::App(proof, on))?;
        if on == plain_on { return Ok(proof) }
        let start = self.see(on)?;
        let start = self.tidy(start)?;
        let same = self.same(on, plain_on)?;
        let (from, v) = (self.type_of(plain_on)?, self.var(0)?);
        let f = self.shift(plain_f, 1)?;
        let f = self.put(N::App(f, v))?;
        let f = self.put(N::Lam(from, f))?;
        let step = self.applied_to(f, to, start, same)?;
        let middle = self.call(f, &[start])?;
        self.joined(to, [seen, middle], proof, step)
    }

    /// An `if` whose arms use what the test has found. The two tests may be about different numbers, such as the lengths of
    /// the two vectors, which are the same.
    fn of_test(&mut self, a: &[Local], b: &[Local]) -> Result<Local> {
        let (&[p, from, one, x, y], &[q, to, other, u, v]) = (a, b) else { unreachable!() };
        let m = self.function(from)?;
        let (there, back) = (self.moved(p, q, false)?, self.moved(p, q, true)?);
        let yes = self.with_proofs(&Round { m: m.0, first: x, second: u })?;
        let no = self.same(y, v)?;
        self.made(THROUGH, "Condition::choose_through", &[p, q, from, to, m.0, one, other, there, back, x, y, u, v, yes, no])
    }

    fn of_split(&mut self, a: &[Local], b: &[Local], raw: Local) -> Result<Local> {
        let (&[_, x, y, one, _], &[_, u, v, other, _]) = (a, b) else { unreachable!() };
        let from = self.type_of(raw)?;
        let (m, same) = (self.function(from)?, self.same(one, other)?);
        let mut arms = vec![];
        for (first, second) in [(x, u), (y, v)] { arms.push(self.with_proofs(&Round { m: m.0, first, second })?); }
        self.made(THROUGH, "Bool::split_through", &[from, m.1, m.0, one, other, same, x, y, u, v, arms[0], arms[1]])
    }

    /// `P → Q`, or `back`, where they say the same about things that are the same.
    fn moved(&mut self, p: Local, q: Local, back: bool) -> Result<Local> {
        let (p, q) = (self.tidy(p)?, self.tidy(q)?);
        if p == q { let v = self.var(0)?; return self.put(N::Lam(p, v)) }
        let mut leaves = vec![];
        let Some(tree) = self.apart(p, q, &mut leaves, false)?.filter(|t| !matches!(t, Tree::Leaf(_))) else { return Err(self.stuck("these tests don't go together", p, q)) };
        let sort = self.type_of(q)?;
        let mut pairs = vec![];
        for (x, y) in leaves {
            let start = self.see(x)?;
            let start = self.tidy(start)?;
            pairs.push((start, y, self.same(x, y)?));
        }
        // `P = Q`, and then along it.
        let same = self.one_by_one(sort, &pairs, |t, xs| t.grown(&tree, xs))?;
        let (s1, p1, v0, v1) = (self.shift(sort, 1)?, self.shift(p, 1)?, self.var(0)?, self.var(1)?);
        let path = self.put(N::Id(s1, p1, v0))?;
        // `λ y (_: P = y). P → y`, or the other way.
        let p2 = self.shift(p, 2)?;
        let (a, b) = if back { (v1, p2) } else { (p2, v1) };
        let b = self.shift(b, 1)?;
        let claim = self.put(N::Pi(a, b))?;
        let inner = self.put(N::Lam(path, claim))?;
        let motive = self.put(N::Lam(sort, inner))?;
        let start = self.put(N::Lam(p, v0))?;
        self.put(N::J(motive, start, same))
    }

    /// The proof about one arm, whose fields are the binders of `goal`.
    fn arm(&mut self, goal: Local, raw: Local, plain: Local) -> Result<Local> {
        let goal = self.el.a.beta(goal)?;
        if let N::Pi(field, rest) = self.el.a.get(goal) {
            let plain_field = self.next_domain(plain)?;
            let body = self.under(field, |t| {
                let v = t.var(0)?;
                let (f, g) = (t.shift(raw, 1)?, t.shift(plain, 1)?);
                let own = [t.shift(field, 1)?, t.shift(plain_field, 1)?];
                t.pair_types(own[0], own[1])?;
                let x = t.see(v)?;
                let (f, g) = (t.call(f, &[v])?, t.call(g, &[x])?);
                t.arm(rest, f, g)
            })?;
            return self.put(N::Lam(field, body))
        }
        self.same(raw, plain)
    }

    /// Two loops of the same form.
    fn of_loops(&mut self, a: &[Local], b: &[Local], raw: Local, plain: Local) -> Result<Local> {
        let ((form, first), (other, second)) = (self.loop_of(a[2], raw)?, self.loop_of(b[2], plain)?);
        if form != other { return Err(self.stuck("these loops have another form", raw, plain)) }
        let (form, law) = (LOOPS[form].1, LOOPS[form].2);
        if form.starts_with("Loop::repeat") { return self.of_while(&first, &second, a[3], b[3], law) }
        let (start, plain_start) = (self.el.a.whnf(self.el.module, a[3], self.d)?, self.el.a.whnf(self.el.module, b[3], self.d)?);
        let ((_, s), (_, t)) = (self.el.a.head_args(start), self.el.a.head_args(plain_start));
        if s.len() != 4 || t.len() != 4 { return Err(self.stuck("a loop that starts with something computed", start, plain_start)) }
        // `(what is gone over, the other variables)`.
        let ([over, state], [plain_over, plain_state]) = ([s[2], s[3]], [t[2], t[3]]);
        let (state_ty, plain_ty) = (self.type_of(state)?, self.type_of(plain_state)?);
        self.pair_types(state_ty, plain_ty)?;
        for (&x, &y) in first.iter().zip(&second) { if let (Ok(a), Ok(_)) = (self.type_of(x), self.type_of(y)) && matches!(self.el.a.get(a), N::Sort(_)) { self.pair_types(x, y)? } }
        let (m, m_to) = self.function(state_ty)?;
        let (state_same, over_same) = (self.same(state, plain_state)?, self.same(over, plain_over)?);
        let ends = [state, plain_state, state_same];
        match (form, &first[..], &second[..]) {
            ("Loop::each", &[item, from, first], &[_, _, second]) => {
                let round = self.binder(item, &Round { m, first, second }, Kind::Both, &mut |t, r| t.a_state(from, 1, r))?;
                self.made(THROUGH, law, &[&[item, from, m_to, first, second, m, round, over, plain_over][..], &ends[..2], &[over_same, state_same]].concat())
            }
            ("Loop::each_until", &[item, from, out, first, end], &[_, _, _, second, plain_end]) => {
                let (r, r_to) = self.function(out)?;
                let round = self.binder(item, &Round { m, first, second }, Kind::Both, &mut |t, r| t.a_state(from, 1, r))?;
                let done = self.a_state(from, 0, &Round { m, first: end, second: plain_end })?;
                self.made(THROUGH, law, &[&[item, from, m_to, out, r_to, first, second, end, plain_end, m, r, round, done, over, plain_over][..], &ends[..2], &[over_same, state_same]].concat())
            }
            ("Loop::count", &[from, n, first], &[_, k, second]) => {
                let (number, same) = (self.put(N::Nat)?, self.same(n, k)?);
                let round = self.bounded(number, from, &Round { m, first, second })?;
                self.made(THROUGH, law, &[&[from, m_to, n, k, first, second, m, same, round][..], &ends].concat())
            }
            ("Loop::count_until", &[from, out, n, first, end], &[_, _, k, second, plain_end]) => {
                let ((r, r_to), number, same) = (self.function(out)?, self.put(N::Nat)?, self.same(n, k)?);
                let round = self.bounded(number, from, &Round { m, first, second })?;
                let done = self.a_state(from, 0, &Round { m, first: end, second: plain_end })?;
                self.made(THROUGH, law, &[&[from, m_to, out, r_to, n, k, first, second, end, plain_end, m, r, same, round, done][..], &ends].concat())
            }
            ("Loop::count_by", &[number, from, count, n, first], &[_, _, _, k, second]) => {
                let same = self.same(n, k)?;
                let round = self.bounded(number, from, &Round { m, first, second })?;
                self.made(THROUGH, law, &[&[number, from, m_to, count, n, k, first, second, m, same, round, over, plain_over][..], &ends[..2], &[over_same, state_same]].concat())
            }
            ("Loop::count_by_until", &[number, from, out, count, n, first, end], &[_, _, _, _, k, second, plain_end]) => {
                let ((r, r_to), same) = (self.function(out)?, self.same(n, k)?);
                let round = self.bounded(number, from, &Round { m, first, second })?;
                let done = self.a_state(from, 0, &Round { m, first: end, second: plain_end })?;
                self.made(THROUGH, law, &[&[number, from, m_to, out, r_to, count, n, k, first, second, end, plain_end, m, r, same, round, done, over, plain_over][..], &ends[..2], &[over_same, state_same]].concat())
            }
            ("Source::until", &[source_ty, item, from, out, source, first, end], &[_, _, _, _, _, second, plain_end]) => {
                let (r, r_to) = self.function(out)?;
                let round = self.binder(item, &Round { m, first, second }, Kind::Both, &mut |t, r| {
                    let source_ty = t.shift(source_ty, 1)?;
                    t.binder(source_ty, r, Kind::Both, &mut |t, r| t.a_state(from, 2, r))
                })?;
                let done = self.binder(source_ty, &Round { m, first: end, second: plain_end }, Kind::Both, &mut |t, r| t.a_state(from, 1, r))?;
                self.made(THROUGH, law, &[&[source_ty, item, from, m_to, out, r_to, source, first, second, end, plain_end, m, r, round, done, over, plain_over][..], &ends[..2], &[over_same, state_same]].concat())
            }
            _ => Err(self.stuck("this loop was made in another way", raw, plain)),
        }
    }

    /// `λ s => …`, for a state whose type is from `by` binders further out.
    fn a_state(&mut self, from: Local, by: u32, round: &Round) -> Result<Local> {
        let from = self.shift(from, by)?;
        self.binder(from, round, Kind::State, &mut |t, r| t.same(r.first, r.second))
    }

    /// A round that has a proof that its number is below the last one. In the two programs that isn't the same number.
    fn bounded(&mut self, number: Local, from: Local, round: &Round) -> Result<Local> {
        self.binder(number, round, Kind::Both, &mut |t, r| {
            let from = t.shift(from, 1)?;
            t.binder(from, r, Kind::State, &mut |t, r| t.with_proofs(r))
        })
    }

    /// `λ h g => …`, for rounds that take a proof each.
    fn with_proofs(&mut self, round: &Round) -> Result<Local> {
        let (h, g) = (self.next_domain(round.first)?, self.next_domain(round.second)?);
        self.binder(h, round, Kind::First, &mut |t, r| {
            let g = t.shift(g, 1)?;
            t.binder(g, r, Kind::Second, &mut |t, r| t.same(r.first, r.second))
        })
    }

    /// `while`, where the test and the measure are about the state.
    fn of_while(&mut self, first: &[Local], second: &[Local], state: Local, plain_state: Local, law: &str) -> Result<Local> {
        // With a way out, a round has the proof that it gets lower in what it gives. Without one, that is by itself.
        let (&[from, out, down, p, test, after, ref lower @ .., end], &[plain_from, plain_out, falls, g, asks, next, ref plain_lower @ .., plain_end]) = (first, second) else { return Err(err("`through`: this `while` was made in another way")) };
        self.pair_types(from, plain_from)?;
        self.pair_types(out, plain_out)?;
        let ((m, m_to), (r, r_to), start) = (self.function(from)?, self.function(out)?, self.same(state, plain_state)?);
        let mut tests = vec![];
        for back in [false, true] { tests.push(self.binder(from, &Round { m, first: p, second: g }, Kind::State, &mut |t, r| t.moved(r.first, r.second, back))?); }
        let round = self.binder(from, &Round { m, first: after, second: next }, Kind::State, &mut |t, r| t.with_proofs(r))?;
        let done = self.a_state(from, 0, &Round { m, first: end, second: plain_end })?;
        let mut given = [&[from, m_to, out, r_to, down, p, test, after][..], lower, &[end, falls, g, asks, next], plain_lower, &[plain_end, m, r, tests[0], tests[1]]].concat();
        if lower.is_empty() {
            let start = self.made(THROUGH, law, &given)?;
            let claim = self.next_domain(start)?;
            let claim = self.el.a.whnf(self.el.module, claim, self.d)?;
            let N::Pi(_, each) = self.el.a.get(claim) else { return Err(err("`through`: this `while` was made in another way")) };
            let less = self.under(from, |t| t.gets_lower(each))?;
            given.push(self.put(N::Lam(from, less))?);
        }
        given.extend([round, done, state, plain_state, start]);
        self.made(THROUGH, law, &given)
    }

    /// Which form a loop has, and what it was made with.
    fn loop_of(&mut self, x: Local, whole: Local) -> Result<(usize, Vec<Local>)> {
        let mut x = x;
        for _ in 0..20 {
            let (head, args) = self.el.a.head_args(x);
            if let Some(form) = LOOPS.iter().position(|l| self.is(head, l.0, l.1)) { return Ok((form, args)) }
            let Some(next) = self.el.a.next_form(self.el.module, x, self.d)? else { break };
            x = self.el.a.beta(next)?;
        }
        Err(self.stuck("this loop has no form that is known", x, whole))
    }

    /// The type of what a function takes next.
    fn next_domain(&mut self, f: Local) -> Result<Local> {
        let ty = self.type_of(f)?;
        Ok(self.el.a.function(self.el.module, ty, self.d)?.0)
    }

    /// `λ x => …`, where `run` proves something about what the two functions of a round give for `x`.
    fn binder(&mut self, ty: Local, round: &Round, kind: Kind, run: &mut dyn FnMut(&mut Self, &Round) -> Result<Local>) -> Result<Local> {
        let body = self.under(ty, |t| {
            let v = t.var(0)?;
            let mut next = Round { m: t.shift(round.m, 1)?, first: t.shift(round.first, 1)?, second: t.shift(round.second, 1)? };
            if kind != Kind::Second { next.first = t.call(next.first, &[v])? }
            if kind != Kind::First { let x = if kind == Kind::State { t.call(next.m, &[v])? } else { v }; next.second = t.call(next.second, &[x])? }
            run(t, &next)
        })?;
        self.put(N::Lam(ty, body))
    }
}

/// One round of two loops, as far as both have what they take. `m` is how the state is seen.
struct Round { m: Local, first: Local, second: Local }

/// Who gets a binder: both, both but one gets it as it is seen, or one of them.
#[derive(Clone, Copy, PartialEq)]
enum Kind { Both, State, First, Second }

/// A term with places in it.
enum Tree { Same(Local), Leaf(usize), Apply(Local, Vec<Tree>), Inside(Local, Vec<Tree>) }
