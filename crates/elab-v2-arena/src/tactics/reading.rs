//! Reading a term as data, the way instances say it.
//!
//! An instance of a class such as `Reads<K>(xs, x)` has data, and a proof that the
//! data means `x` if the entries of `xs` are its unknowns. One reads `x + y`, given
//! how `x` and `y` were read. The search for instances could put them together, but
//! it would unify a whole type at each step, and it can't find `xs`. So each instance
//! is taken apart once, and then one walk goes over the term. What no instance
//! reads is an unknown, and gets the next place in `xs`.
//!
//! An instance such as `Reads<K>(xs, value(e, xs))`, with the data `e`, says what data
//! means. If a class has one, no proof is written for what is so by computing. The
//! small kernel checks a proof once for each place where it stands, and these are nested.
//!
//! Nothing here is trusted: the kernel checks what it comes to.
use super::{Elab, Error, Result, err, k};
use crate::solve::Node::{self, *};
use crate::{E, Mode, instance::Head};
use heather_k1::hash::HashMap;
use k::LevelExpr as L;
use std::sync::Arc;

const LIST: &str = "std::data::list::core";

/// An exponent such as `x ^ 1000` stays whole. Up to here it is written out.
const COUNTED: u64 = 64;

/// A term with places for the parameters of an instance.
enum Shape { Place(usize), Global(u32, Vec<L>), Leaf(Node), App(Box<Shape>, Box<Shape>), Succ(Box<Shape>) }

/// What is in front of the term that an instance reads.
enum Front { Function(Shape), Succ, Any }

/// An instance, taken apart. The places are its parameters. The place of an
/// instance for a part is the data of that part.
struct Rule {
    instance: u32,
    /// Where each of its universes is among those of the class.
    levels: Vec<usize>,
    /// What the class is given before the list, and the place of the list.
    given: Vec<Shape>,
    list: usize,
    front: Front,
    args: Vec<Shape>,
    /// What has to be read for this, by place. The others come from the term.
    parts: Vec<Option<Shape>>,
    data: Shape,
    /// Places that the data has from the term itself. It only says something if
    /// they are values.
    numbers: Vec<usize>,
    /// Whether the data means the term by computing, if that is so for the parts.
    computes: bool,
}

/// How a class reads terms.
pub(crate) struct Ways {
    rules: Vec<Rule>,
    /// The instance that reads an unknown, and the place of its number.
    unknown: (Rule, usize),
    /// The instance that says what data means.
    meaning: Option<Rule>,
    /// All that there were, to see when there are more.
    from: Vec<u32>,
}

/// What a term was read as, and the step that did it.
#[derive(Clone, Copy)]
pub(super) struct Done { pub data: E, step: usize, pub computes: bool }

/// An instance that was used, with what is in its places.
/// Without a rule, it is the one for an unknown.
struct Step { rule: Option<usize>, places: Vec<Option<E>>, parts: Vec<Option<Done>> }

struct Operation { function: E, args: usize, rules: Vec<usize> }

pub(super) struct Reading {
    ways: Arc<Ways>,
    /// For each rule its universes, and what is known of its places.
    known: Vec<(u32, Vec<Option<E>>)>,
    unknown: (u32, Vec<Option<E>>),
    meaning: (u32, Vec<Option<E>>),
    operations: Vec<Operation>,
    constants: Vec<(E, usize)>,
    pub unknowns: Vec<E>,
    /// Whether to look inside of definitions.
    pub unfold: bool,
    seen: HashMap<(E, usize), Option<usize>>,
    done: HashMap<E, Done>,
    steps: Vec<Step>,
}

impl Elab<'_, '_> {
    /// For `Reads<M>(?xs, a * b)`, a class about a list and a thing like its entries:
    /// the list, if nothing says what is in it, and the type of an entry.
    pub(crate) fn open_list(&mut self, goal: E) -> Result<Option<(E, E)>> {
        let (Global(id, ls), args) = self.a.head_args(goal) else { return Ok(None) };
        let [ref given @ .., list, _] = args[..] else { return Ok(None) };
        if !self.a.open_head(list) || !self.module.families.get(&id).is_some_and(|f| f.class) { return Ok(None) }
        let ty = self.a.fields(self.module, id, ls, given)?;
        let Pi(of, rest) = self.a.get(ty) else { return Ok(None) };
        let Pi(one, _) = self.a.get(rest) else { return Ok(None) };
        let (Global(list_type, _), &[element]) = (self.a.head_of(of), &self.a.head_args(of).1[..]) else { return Ok(None) };
        if self.module.library(LIST, "List") != Some(list_type) || self.a.shift(element, 1)? != one { return Ok(None) }
        Ok(Some((self.a.zonk(list)?, of)))
    }

    /// Read the terms of these goals, which are about one list, and put in the
    /// list what no instance reads.
    pub(crate) fn collect_unknowns(&mut self, list: E, of: E, goals: &[(E, E)]) -> Result<()> {
        let (mut readings, mut done): (Vec<(E, Reading)>, _) = (vec![], vec![]);
        let mut unknowns = vec![];
        for &(_, goal) in goals {
            let goal = self.a.zonk(goal)?;
            let App(rest, x) = self.a.get(goal) else { return Err("instance arity".into()) };
            let App(class, _) = self.a.get(rest) else { return Err("instance arity".into()) };
            if self.a.unsolved(x)? > 0 { return Err(err(format!("nothing says what `{}` should read", self.format_local(goal, self.ctx.len())))) }
            let i = match readings.iter().position(|r| r.0 == class) {
                Some(i) => i,
                None => { readings.push((class, self.ways_to_read(class)?)); readings.len() - 1 }
            };
            let r = &mut readings[i].1;
            r.unknowns = std::mem::take(&mut unknowns);
            done.push((i, self.read_term(r, x, 0)?));
            unknowns = std::mem::take(&mut r.unknowns);
        }
        let (Global(_, ls), args) = self.a.head_args(of) else { return Err("instance arity".into()) };
        let make = |name| self.module.library(LIST, name).ok_or("reading a term needs the library's `List`");
        let (nil, cons) = (self.a.put(Global(make("Nil")?, ls))?, self.a.put(Global(make("Cons")?, ls))?);
        let (nil, cons) = (self.a.apply(nil, &args)?, self.a.apply(cons, &args)?);
        let mut entries = nil;
        for x in unknowns.into_iter().rev() { entries = self.a.apply(cons, &[x, entries])?; }
        let mut found = vec![(list, entries)];
        for (&(hole, _), (i, done)) in goals.iter().zip(done) { found.push((hole, self.instance_of(&readings[i].1, done, entries)?)); }
        self.a.fill(self.module, &found)
    }

    /// How a class reads terms. It is given up to its list and the term.
    pub(super) fn ways_to_read(&mut self, class: E) -> Result<Reading> {
        let (Global(id, ls), given) = self.a.head_args(class) else { return Err(err("expected a class")) };
        let mut key = vec![Head::Global(id)];
        key.extend(given.iter().map(|_| Head::Any).chain([Head::Any; 2]));
        self.module.request_instances(&key);
        self.module.settled()?;
        self.module.reads.borrow_mut().record_class(self.module.head_name(key[0]));
        let entries: Vec<_> = self.module.candidates(key).into_iter().map(|x| (x.0, x.1.clone())).collect();
        let from: Vec<_> = entries.iter().map(|x| x.0).collect();
        let known = self.module.ways.borrow().get(&id).filter(|w| w.from == from).cloned();
        let ways = match known {
            Some(ways) => ways,
            None => {
                let mark = self.a.mark();
                let ways = self.ways_of(id, entries);
                self.a.rollback(mark);
                let ways = Arc::new(ways?);
                self.module.ways.borrow_mut().insert(id, ways.clone());
                ways
            }
        };
        let levels = self.a.levels.args(ls).to_vec();
        let (ls, places) = self.given_places(&ways.unknown.0, &levels, &given)?;
        let unknown = (ls, places.ok_or("instance arity")?);
        let meaning = match &ways.meaning { Some(rule) => self.given_places(rule, &levels, &given)?, None => (0, None) };
        let meaning = (meaning.0, meaning.1.unwrap_or_default());
        let mut r = Reading { ways: ways.clone(), known: vec![], unknown, meaning, operations: vec![], constants: vec![], unknowns: vec![], unfold: false,
            seen: HashMap::default(), done: HashMap::default(), steps: vec![] };
        for (i, rule) in ways.rules.iter().enumerate() {
            let (ls, places) = self.given_places(rule, &levels, &given)?;
            if let Some(places) = &places && let Front::Function(function) = &rule.front {
                let mut f = self.fill_shape(function, ls, places)?;
                // A field of a known instance is the function that it names.
                if matches!(self.a.head_args(f).0, Global(id, _) if self.module.observations.contains_key(&id)) { f = self.a.whnf(self.module, f, 0)?; }
                let args = rule.args.len();
                if args == 0 { r.constants.push((f, i)); }
                else if let Some(o) = r.operations.iter_mut().find(|o| o.function == f && o.args == args) { o.rules.push(i); }
                else { r.operations.push(Operation { function: f, args, rules: vec![i] }); }
            }
            // An instance for another type reads nothing here.
            r.known.push((ls, places.unwrap_or_default()));
        }
        Ok(r)
    }

    fn ways_of(&mut self, class: u32, entries: Vec<(u32, Vec<Mode>)>) -> Result<Ways> {
        let from = entries.iter().map(|x| x.0).collect();
        let (mut rules, mut unknown, mut meaning) = (vec![], None, None);
        for (instance, modes) in entries {
            let rule = self.take_apart(class, instance, &modes)?;
            if matches!(rule.data, Shape::Place(i) if rule.parts[i].is_none()) { if meaning.is_none() { meaning = Some(rule); } continue }
            if !rule.args.iter().any(|x| x.has(rule.list)) { rules.push(rule); continue }
            let [place] = rule.numbers[..] else { return Err(self.no_way(instance, "the entry of the list has to have a number")) };
            // As with any instances, the first is this module's own, or the youngest.
            if unknown.is_none() { unknown = Some((rule, place)); }
        }
        let mut unknown: (Rule, usize) = unknown.ok_or_else(|| err(format!("`{}` can't read a term without an instance for an unknown, which is an entry of the list",
            self.module.declared_name(class).unwrap_or("?"))))?;
        if let Some(meaning) = &meaning {
            for rule in rules.iter_mut().chain([&mut unknown.0]) { rule.computes = self.rule_computes(meaning, rule)?; }
        }
        Ok(Ways { rules, unknown, meaning, from })
    }

    /// Whether the data of a rule means its term by computing, if that is so for its parts.
    fn rule_computes(&mut self, meaning: &Rule, rule: &Rule) -> Result<bool> {
        let own = self.a.levels.fresh_args(rule.levels.len() as u16)?;
        let mut levels = vec![0; meaning.levels.iter().chain(&rule.levels).map(|&at| at + 1).max().unwrap_or(0)];
        for (&at, l) in rule.levels.iter().zip(self.a.levels.args(own).to_vec()) { levels[at] = l; }
        let mut places = vec![];
        for i in 0..rule.parts.len() { places.push(Some(self.a.put(Var(i as u32))?)); }
        let given = rule.given.iter().map(|x| self.fill_shape(x, own, &places)).collect::<Result<Vec<_>>>()?;
        let (ls, Some(mut known)) = self.given_places(meaning, &levels, &given)? else { return Ok(false) };
        known[meaning.list] = places[rule.list];
        let Shape::Place(data) = meaning.data else { return Ok(false) };
        let mut means = |el: &mut Self, x: E| { known[data] = Some(x); el.subject(meaning, ls, &known) };
        // Each part is what its data means.
        let mut parts = HashMap::default();
        for (i, part) in rule.parts.iter().enumerate() {
            let Some(part) = part else { continue };
            let (part, value) = (self.fill_shape(part, own, &places)?, means(self, places[i].unwrap())?);
            parts.insert(self.a.whnf(self.module, value, 0)?, part);
            parts.insert(value, part);
        }
        let whole = self.fill_shape(&rule.data, own, &places)?;
        let whole = means(self, whole)?;
        let whole = self.a.whnf(self.module, whole, 0)?;
        let whole = self.with_parts(whole, &mut parts)?;
        let subject = self.subject(rule, own, &places)?;
        Ok(self.a.equal_within(self.module, whole, subject))
    }

    /// The term that a rule reads.
    fn subject(&mut self, rule: &Rule, ls: u32, places: &[Option<E>]) -> Result<E> {
        let mut x = match &rule.front {
            Front::Function(f) => self.fill_shape(f, ls, places)?,
            Front::Succ => { let n = self.fill_shape(&rule.args[0], ls, places)?; return self.a.put(Succ(n)) }
            Front::Any => return self.fill_shape(&rule.args[0], ls, places),
        };
        for y in &rule.args { let y = self.fill_shape(y, ls, places)?; x = self.a.put(App(x, y))?; }
        Ok(x)
    }

    /// A term with others put in for some of its parts. No binder is crossed.
    fn with_parts(&mut self, x: E, known: &mut HashMap<E, E>) -> Result<E> {
        if let Some(&y) = known.get(&x) { return Ok(y) }
        self.a.tick(0)?;
        let node = self.a.get(x);
        let node = node.map(|y, binds| if binds == 0 { self.with_parts(y, known) } else { Ok(y) })?;
        let y = self.a.put(node)?;
        known.insert(x, y);
        Ok(y)
    }

    fn no_way(&self, instance: u32, why: &str) -> Box<Error> {
        err(format!("the instance `{}` can't read a term: {why}", self.module.declared_name(instance).unwrap_or("?")))
    }

    /// Take an instance of a class apart, with its parameters as variables.
    fn take_apart(&mut self, class: u32, instance: u32, modes: &[Mode]) -> Result<Rule> {
        let strange = |el: &Self, what: &str| el.no_way(instance, what);
        let (f, mut t) = self.global(instance, None)?;
        let Global(_, own) = self.a.get(f) else { return Err("expected an instance".into()) };
        let mut domains = vec![];
        for _ in modes {
            let Pi(dom, rest) = self.a.get(t) else { return Err("instance arity".into()) };
            domains.push(dom);
            t = rest;
        }
        let n = domains.len();
        let (Global(_, ls), args) = self.a.head_args(t) else { return Err(strange(self, "its type isn't the class")) };
        let &[ref given @ .., list, subject] = &args[..] else { return Err("instance arity".into()) };
        let Var(list_place) = self.a.get(list) else { return Err(strange(self, "the list of unknowns has to be a parameter")) };
        let list_place = n - 1 - list_place as usize;
        let mut slots = vec![];
        for &l in self.a.levels.args(own).to_vec().iter() { slots.push(self.a.levels.resolve(l)?); }
        let mut whose = vec![];
        for &l in self.a.levels.args(ls).to_vec().iter() { whose.push(self.a.levels.resolve(l)?); }
        let levels = slots.iter().map(|l| whose.iter().position(|w| w == l)).collect::<Option<Vec<_>>>()
            .ok_or_else(|| strange(self, "it has a universe that the class doesn't name"))?;
        let mut shapes = Shapes { class, slots, params: n };
        let mut parts = vec![];
        for (i, &dom) in domains.iter().enumerate() {
            let (head, args) = self.a.head_args(dom);
            parts.push(if modes[i] == Mode::Inst && matches!(head, Global(c, _) if c == class) {
                shapes.params = i;
                Some(self.shape(*args.last().unwrap(), &shapes)?.ok_or_else(|| strange(self, "what a part of it reads has a binder"))?)
            } else { None });
        }
        shapes.params = n;
        let given = given.iter().map(|&x| self.shape(x, &shapes)).collect::<Result<Option<Vec<_>>>>()?;
        let subject = self.shape(subject, &shapes)?;
        let (Some(given), Some(subject)) = (given, subject) else { return Err(strange(self, "there is a binder in its type")) };
        let mut whole = f;
        for i in 0..n { let x = self.a.put(Var((n - 1 - i) as u32))?; whole = self.a.put(App(whole, x))?; }
        let field = self.module.families.get(&class).ok_or("expected a class")?.projections[0].clone();
        let data = self.project(whole, t, &field)?.0;
        let data = self.data_of(data, 0)?;
        let data = self.shape(data, &shapes)?.ok_or_else(|| strange(self, "there is a binder in its data"))?;
        let (front, args) = subject.operation(&|i| given.iter().any(|x| x.has(i)));
        // All places have to come from the term, the class, or the parts.
        let there = |i: usize| i == list_place || parts[i].is_some() || given.iter().chain(&args).any(|x| x.has(i)) || matches!(front, Front::Function(ref f) if f.has(i));
        if let Some(i) = (0..n).find(|&i| !there(i)) { return Err(strange(self, &format!("nothing says what its parameter {} is", i + 1))) }
        if data.has(list_place) { return Err(strange(self, "the list of unknowns is in its data")) }
        let numbers = (0..n).filter(|&i| parts[i].is_none() && !given.iter().any(|x| x.has(i)) && data.has(i)).collect();
        Ok(Rule { instance, levels, given, list: list_place, front, args, parts, data, numbers, computes: false })
    }

    /// The universes of a rule and the places that the class says, or no
    /// places if the rule is about another type.
    fn given_places(&mut self, rule: &Rule, levels: &[u32], given: &[E]) -> Result<(u32, Option<Vec<Option<E>>>)> {
        let ls = self.a.levels.list(rule.levels.iter().map(|&i| levels[i]).collect())?;
        let mut places = vec![None; rule.parts.len()];
        for (shape, &x) in rule.given.iter().zip(given) {
            // A rule for `BitVec(n)` also reads a term of type `u32`. Look
            // through an alias on a class argument only when the written
            // application didn't match. It may have filled some places.
            let before = matches!(shape, Shape::App(..)).then(|| places.clone());
            if self.fits_shape(shape, x, ls, &mut places, false)? { continue }
            let Some(old) = before else { return Ok((ls, None)) };
            places = old;
            let y = self.a.whnf(self.module, x, 0)?;
            if y == x || !self.fits_shape(shape, y, ls, &mut places, false)? { return Ok((ls, None)) }
        }
        Ok((ls, Some(places)))
    }

    /// Data as far as it is known, down to what its constructors are given.
    fn data_of(&mut self, x: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let x = self.a.whnf(self.module, x, 0)?;
        if let Succ(n) = self.a.get(x) { let n = self.data_of(n, d + 1)?; return self.a.put(Succ(n)) }
        let (Global(id, ls), args) = self.a.head_args(x) else { return Ok(x) };
        if args.is_empty() || self.module.built_by(id).is_none() { return Ok(x) }
        let args = args.iter().map(|&x| self.data_of(x, d + 1)).collect::<Result<Vec<_>>>()?;
        let head = self.a.put(Global(id, ls))?;
        self.a.apply(head, &args)
    }

    /// Whether `x` is data that is known to the end, and which.
    fn number(&mut self, x: E, unfold: bool, d: usize) -> Result<Option<E>> {
        self.a.tick(d)?;
        let mut x = self.a.zonk(x)?;
        for round in 0..2 {
            match self.a.get(x) {
                Zero | Lit(_) => return Ok(Some(x)),
                Succ(n) => return Ok(match self.number(n, unfold, d + 1)? { Some(n) => Some(self.a.put(Succ(n))?), None => None }),
                _ => {}
            }
            let (Global(id, ls), args) = self.a.head_args(x) else { return Ok(None) };
            if self.module.built_by(id).is_some() {
                let mut known = vec![];
                for &x in args.iter() { let Some(y) = self.number(x, unfold, d + 1)? else { return Ok(None) }; known.push(y); }
                let head = self.a.put(Global(id, ls))?;
                return self.a.apply(head, &known).map(Some)
            }
            if round == 1 || !unfold { break }
            x = self.a.whnf(self.module, x, 0)?;
        }
        Ok(None)
    }

    /// A term as a shape, or nothing if it has a binder.
    fn shape(&mut self, x: E, of: &Shapes) -> Result<Option<Shape>> {
        self.a.tick(0)?;
        Ok(Some(match self.a.get(x) {
            Var(i) => Shape::Place(of.params.checked_sub(1 + i as usize).ok_or("scope")?),
            Global(id, ls) => {
                let mut levels = vec![];
                for &l in self.a.levels.args(ls).to_vec().iter() {
                    let l = self.a.levels.resolve(l)?;
                    let mut own = L::constant(l.floor());
                    for &(p, k) in l.offsets() {
                        let Some(i) = of.slots.iter().position(|s| *s == L::param(p)) else { return Ok(None) };
                        own = own.max(&L::param(i as u16).add(k).map_err(|_| "level overflow")?);
                    }
                    levels.push(own);
                }
                Shape::Global(id, levels)
            }
            node @ (Nat | Zero | Lit(_)) => Shape::Leaf(node),
            Succ(n) => { let Some(n) = self.shape(n, of)? else { return Ok(None) }; Shape::Succ(n.into()) }
            App(f, y) => {
                // The data of a part.
                if let (Global(id, _), args) = self.a.head_args(x) && self.module.observations.get(&id).is_some_and(|o| o.0 == of.class) && id == of.class + 2
                    && let Some(&part) = args.last() && let Var(_) = self.a.get(part) { return self.shape(part, of) }
                let (Some(f), Some(y)) = (self.shape(f, of)?, self.shape(y, of)?) else { return Ok(None) };
                Shape::App(f.into(), y.into())
            }
            _ => return Ok(None),
        }))
    }

    fn fill_shape(&mut self, shape: &Shape, ls: u32, places: &[Option<E>]) -> Result<E> {
        match shape {
            Shape::Place(i) => places[*i].ok_or_else(|| Box::<Error>::from("instance arity")),
            Shape::Global(id, levels) => {
                let levels = levels.iter().map(|l| self.a.levels.instantiate(l, ls)).collect::<Result<_>>()?;
                let levels = self.a.levels.list(levels)?;
                self.a.put(Global(*id, levels))
            }
            Shape::Leaf(node) => self.a.put(*node),
            Shape::App(f, x) => { let (f, x) = (self.fill_shape(f, ls, places)?, self.fill_shape(x, ls, places)?); self.a.put(App(f, x)) }
            Shape::Succ(n) => { let n = self.fill_shape(n, ls, places)?; self.a.put(Succ(n)) }
        }
    }

    /// Whether `x` has this shape, and what is in its places then.
    fn fits_shape(&mut self, shape: &Shape, x: E, ls: u32, places: &mut [Option<E>], unfold: bool) -> Result<bool> {
        self.a.tick(0)?;
        match shape {
            Shape::Place(i) => match places[*i] {
                Some(y) => Ok(x == y || self.same(x, y)?),
                None => { places[*i] = Some(x); Ok(true) }
            },
            Shape::Leaf(Zero | Lit(0)) => { let x = self.head_number(x, unfold)?; Ok(matches!(self.a.get(x), Zero | Lit(0))) }
            Shape::Global(..) | Shape::Leaf(_) => { let y = self.fill_shape(shape, ls, places)?; self.same(x, y) }
            Shape::Succ(shape) => {
                let x = self.head_number(x, unfold)?;
                let before = match self.a.get(x) {
                    Succ(n) => n,
                    Lit(n) if n > 0 && n <= COUNTED => self.a.put(Lit(n - 1))?,
                    _ => return Ok(false),
                };
                self.fits_shape(shape, before, ls, places, unfold)
            }
            Shape::App(f, y) => {
                let x = self.a.zonk(x)?;
                let App(g, z) = self.a.get(x) else { return Ok(false) };
                Ok(self.fits_shape(f, g, ls, places, unfold)? && self.fits_shape(y, z, ls, places, unfold)?)
            }
        }
    }

    fn head_number(&mut self, x: E, unfold: bool) -> Result<E> {
        let x = self.a.zonk(x)?;
        if unfold { self.a.whnf(self.module, x, 0) } else { Ok(x) }
    }

    pub(super) fn read_term(&mut self, r: &mut Reading, x: E, d: usize) -> Result<Done> {
        self.a.tick(d)?;
        let x = self.a.zonk(x)?;
        if let Some(&done) = r.done.get(&x) { return Ok(done) }
        let done = self.read_new(r, x, d)?;
        r.done.insert(x, done);
        Ok(done)
    }

    fn read_new(&mut self, r: &mut Reading, x: E, d: usize) -> Result<Done> {
        let ways = r.ways.clone();
        let mut t = x;
        loop {
            t = self.a.beta(t)?;
            // A number, or the successor of something.
            for (i, rule) in ways.rules.iter().enumerate() {
                let inner = match (&rule.front, self.a.get(t)) { (Front::Any, _) => t, (Front::Succ, Succ(n)) => n, _ => continue };
                let mut places = r.known[i].1.clone();
                if !places.is_empty() && self.fits_shape(&rule.args[0], inner, r.known[i].0, &mut places, r.unfold)?
                    && let Some(done) = self.read_by(r, i, places, d)? { return Ok(done) }
            }
            if let Some(done) = self.read_operation(r, t, d)? { return Ok(done) }
            if !r.unfold { break }
            let next = self.one_step_in(r, t, d)?;
            if next == t { break }
            t = next;
        }
        for i in 0..r.constants.len() {
            let (constant, rule) = r.constants[i];
            if self.same(t, constant)? && let Some(done) = self.read_by(r, rule, r.known[rule].1.clone(), d)? { return Ok(done) }
        }
        let mut place = None;
        for (i, &unknown) in r.unknowns.iter().enumerate() { if self.same(x, unknown)? { place = Some(i); break } }
        let place = place.unwrap_or_else(|| { r.unknowns.push(x); r.unknowns.len() - 1 });
        let place = self.a.put(Lit(place as u64))?;
        let (ls, mut places) = r.unknown.clone();
        places[ways.unknown.1] = Some(place);
        let data = self.fill_shape(&ways.unknown.0.data, ls, &places)?;
        Ok(r.took(None, data, places, vec![], ways.unknown.0.computes))
    }

    fn read_operation(&mut self, r: &mut Reading, t: E, d: usize) -> Result<Option<Done>> {
        let ways = r.ways.clone();
        let most = r.operations.iter().map(|o| o.args).max().unwrap_or(0);
        let (mut f, mut heads, mut args) = (t, vec![], vec![]);
        while args.len() < most && let App(g, x) = self.a.get(f) {
            f = g;
            heads.push(f);
            args.push(x);
        }
        // With all arguments taken off, a function is most often one that was seen before.
        while let Some(f) = heads.pop() {
            let args = &args[..=heads.len()];
            let Some(o) = self.which_operation(r, f, args.len())? else { continue };
            for j in 0..r.operations[o].rules.len() {
                let i = r.operations[o].rules[j];
                let mut places = r.known[i].1.clone();
                let mut fits = true;
                for (shape, &x) in ways.rules[i].args.iter().zip(args.iter().rev()) { fits = fits && self.fits_shape(shape, x, r.known[i].0, &mut places, r.unfold)?; }
                if fits && let Some(done) = self.read_by(r, i, places, d)? { return Ok(Some(done)) }
            }
        }
        Ok(None)
    }

    /// Which operation a function is, if it is one that takes so many arguments.
    fn which_operation(&mut self, r: &mut Reading, f: E, args: usize) -> Result<Option<usize>> {
        if !r.operations.iter().any(|o| o.args == args) { return Ok(None) }
        if let Some(&found) = r.seen.get(&(f, args)) { return Ok(found) }
        let mut found = None;
        for (i, o) in r.operations.iter().enumerate() {
            if o.args == args && self.same(f, o.function)? { found = Some(i); break }
        }
        r.seen.insert((f, args), found);
        Ok(found)
    }

    /// Read `t` by a rule that has its shape, if what should be a number is one.
    fn read_by(&mut self, r: &mut Reading, i: usize, mut places: Vec<Option<E>>, d: usize) -> Result<Option<Done>> {
        let (ways, ls) = (r.ways.clone(), r.known[i].0);
        let rule = &ways.rules[i];
        for &n in &rule.numbers {
            let Some(number) = self.number(places[n].ok_or("instance arity")?, r.unfold, d)? else { return Ok(None) };
            places[n] = Some(number);
        }
        // The small kernel counts up to a number, so with a large one it gets a proof.
        let large = |n: &usize| matches!(places[*n].map(|x| self.a.get(x)), Some(Lit(n)) if n > COUNTED);
        let mut computes = rule.computes && !rule.numbers.iter().any(large);
        let mut parts = vec![None; places.len()];
        for (i, part) in rule.parts.iter().enumerate() {
            let Some(part) = part else { continue };
            let part = self.fill_shape(part, ls, &places)?;
            let done = self.read_term(r, part, d + 1)?;
            computes &= done.computes;
            (places[i], parts[i]) = (Some(done.data), Some(done));
        }
        let data = self.fill_shape(&rule.data, ls, &places)?;
        Ok(Some(r.took(Some(i), data, places, parts, computes)))
    }

    /// The instance that a term was read by, once the list of unknowns is there.
    pub(super) fn instance_of(&mut self, r: &Reading, done: Done, list: E) -> Result<E> { self.instance_at_step(r, done, list, &mut HashMap::default()) }

    fn instance_at_step(&mut self, r: &Reading, done: Done, list: E, made: &mut HashMap<usize, E>) -> Result<E> {
        self.a.tick(0)?;
        if done.computes && let Some(rule) = &r.ways.meaning && let Shape::Place(data) = rule.data {
            let mut x = self.a.put(Global(rule.instance, r.meaning.0))?;
            for (i, &y) in r.meaning.1.iter().enumerate() {
                let y = if i == rule.list { list } else if i == data { done.data } else { y.ok_or("instance arity")? };
                x = self.a.put(App(x, y))?;
            }
            return Ok(x)
        }
        if let Some(&x) = made.get(&done.step) { return Ok(x) }
        let Step { rule, places, parts } = &r.steps[done.step];
        let (rule, ls) = match *rule { Some(i) => (&r.ways.rules[i], r.known[i].0), None => (&r.ways.unknown.0, r.unknown.0) };
        let mut x = self.a.put(Global(rule.instance, ls))?;
        for (i, &y) in places.iter().enumerate() {
            let y = match parts.get(i) {
                Some(Some(part)) => self.instance_at_step(r, *part, list, made)?,
                _ if i == rule.list => list,
                _ => y.ok_or("instance arity")?,
            };
            x = self.a.put(App(x, y))?;
        }
        made.insert(done.step, x);
        Ok(x)
    }

    /// One more definition opened, to see an operation behind it.
    fn one_step_in(&mut self, r: &Reading, t: E, d: usize) -> Result<E> {
        let mut next = self.a.unfold(self.module, t)?;
        if next == t { next = self.recursion_step(t)? }
        if next == t { next = self.field_step(t)? }
        if next == t {
            let mut ends = vec![];
            for o in &r.operations { if let Global(id, _) = self.a.head_args(o.function).0 { ends.push(id); } }
            next = self.a.expose(self.module, t, &|id| ends.contains(&id), d)?;
        }
        Ok(next)
    }
}

impl Reading {
    fn took(&mut self, rule: Option<usize>, data: E, places: Vec<Option<E>>, parts: Vec<Option<Done>>, computes: bool) -> Done {
        self.steps.push(Step { rule, places, parts });
        Done { data, step: self.steps.len() - 1, computes }
    }

    /// Forget all that was read.
    pub(super) fn forget(&mut self) {
        self.unknowns.clear();
        self.seen.clear();
        self.done.clear();
        self.steps.clear();
    }

    pub(super) fn cache_len(&self) -> usize {
        self.done.len() + self.unknowns.len() + self.seen.len()
    }
}

/// What it takes to say where a variable or a universe of an instance is.
struct Shapes { class: u32, slots: Vec<L>, params: usize }

impl Shape {
    fn has(&self, place: usize) -> bool {
        match self {
            Shape::Place(i) => *i == place,
            Shape::Global(..) | Shape::Leaf(_) => false,
            Shape::App(f, x) => f.has(place) || x.has(place),
            Shape::Succ(n) => n.has(place),
        }
    }

    /// What is in front, and its arguments. What the class says belongs to the
    /// function: `add(K, inst)`.
    fn operation(self, given: &dyn Fn(usize) -> bool) -> (Front, Vec<Shape>) {
        if let Shape::Succ(n) = self { return (Front::Succ, vec![*n]) }
        if let Shape::Place(_) = self { return (Front::Any, vec![self]) }
        let (mut f, mut args) = (self, vec![]);
        while let Shape::App(g, x) = f { f = *g; args.push(*x); }
        while args.last().is_some_and(|x| x.only(given)) { f = Shape::App(f.into(), args.pop().unwrap().into()); }
        args.reverse();
        (Front::Function(f), args)
    }

    fn only(&self, places: &dyn Fn(usize) -> bool) -> bool {
        match self {
            Shape::Place(i) => places(*i),
            Shape::Global(..) | Shape::Leaf(_) => true,
            Shape::App(f, x) => f.only(places) && x.only(places),
            Shape::Succ(n) => n.only(places),
        }
    }
}
