//! **The rest of a program only adds to what it has printed.** If the code of a program stops, since there is no more
//! memory, then what it had printed by then has to be a beginning of what it prints in the source. So the reader proves of
//! the source expression that is still to be read that each thing from outside is a later one in its value.
//!
//! This is about the source alone, and has no words in it: a list there can be longer than a word counts, and that is the
//! case in question. So it isn't read as code. The expression is opened step by step. Then there are only a few forms:
//!
//! | The thing is | It is a later one, since |
//! | --- | --- |
//! | the one from before | it is the same |
//! | `Thing::ask(t, r)`, after an answer | it was asked for one more, and that is all that anybody can do with one |
//! | in what a `match` gives | it is so in each arm |
//! | in what a loop gives | each round keeps it (`Loop::rule`) |
//! | in what a function gives that calls itself | the function is equal to loops, by a registered theorem |
use super::*;
use stops::{KINDS, Now};

/// Something that is known to be a later one of `from`: `proof` says `Grows(from, to)`.
#[derive(Clone, Copy)]
pub(super) struct Grown { from: Fun, to: Fun, proof: Fun }

/// A claim about a value. It is a function of the things that it starts from ([Reader::base]) too, since a match that is
/// split can be a part of them: what a loop gave is there before the rest, and in what the rest gives.
#[derive(Clone)]
struct Goal {
    says: Fun,
    /// For the pass of a loop: what is claimed of the next state, and of the result.
    pass: Option<Rc<(Goal, Goal)>>,
}

/// A part of a value: of a pair, or a field of a struct, which is a function.
#[derive(Clone, Copy)]
enum Part { First, Second, Field(Fun) }

/// Parts of `match on { … }(extra…)`, where nobody knows what `on` is.
struct Split { before: Fun, motive: Fun, on: Local, on_ty: Local, extra: Vec<Fun>, parts: Vec<Part> }

/// What goes on with a value once it is no match any more.
type Then<'a, R> = &'a mut dyn FnMut(&mut R, Local, usize) -> Result<Local>;

/// How deep a source expression may go. A recursion on data would go on for ever.
const DEEP: usize = 400;

impl Reader<'_, '_, '_> {
    /// `All_add(first, last(x))`, where `x: ty` leaves for `dest`.
    pub(super) fn adds(&mut self, first: Local, dest: &Dest, x: Local, ty: Local) -> Result<Local> { self.adds_from(first, dest, x, ty, 0) }

    fn adds_from(&mut self, first: Local, dest: &Dest, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let mut base = [None; 6];
        for (of, x) in base.iter_mut().zip(self.first_things(first)?) { if let Some(x) = x { *of = Some(self.t.name(x)?); } }
        let before = (std::mem::replace(&mut self.base, base), self.about.take());
        let proof = self.adds_to(dest, x, ty, deep);
        (self.base, self.about) = before;
        proof
    }

    fn adds_to(&mut self, dest: &Dest, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let of = self.t.name(ty)?;
        let goal = self.goal(of, |me, y| {
            let (first, last) = (me.things_first()?, me.last(dest, y)?.unwrap());
            me.t.call("All_add", &[first, last])
        })?;
        self.grown_in(&goal, x, ty, deep)
    }

    /// After a match on `on`, each arm only adds. `x` is what the whole gives, for any `e` with `on == e`.
    pub(super) fn adds_after(&mut self, to: &Dest, dest: &Dest, on: Local, on_ty: Local, ty: Local, x: Fun, same: Local) -> Result<Local> {
        let whole = self.t.at(x)?;
        let whole = self.t.apply(whole, &[on, same])?;
        let (first, last) = (self.last(to, on)?, self.last(dest, whole)?);
        self.later_claim(first, last, |me| {
            let (on1, on_ty1, ty1) = (me.t.name(on)?, me.t.name(on_ty)?, me.t.name(ty)?);
            let fact = |me: &mut Self, o: Local| -> Result<Local> { let (on, on_ty) = (me.t.at(on1)?, me.t.at(on_ty1)?); me.t.put(N::Id(on_ty, on, o)) };
            let goal = me.goal(on_ty1, |me, o| {
                let fact = fact(me, o)?;
                me.t.ctx.push(fact);
                let (o, q, x) = (me.t.shift(o, 1)?, me.t.var(0)?, me.t.at(x)?);
                let y = me.t.apply(x, &[o, q])?;
                let (a, b) = (me.last(to, o)?.unwrap(), me.last(dest, y)?.unwrap());
                let says = me.t.call("All_add", &[a, b])?;
                me.t.ctx.pop();
                me.t.put(N::Pi(fact, says))
            })?;
            let proof = me.split_on(&goal, on, on_ty, 0, &mut |me, o, deep| {
                let on_ty = me.t.at(on_ty1)?;
                me.each_case(&goal, o, on_ty, deep, &mut |me, o, deep| {
                    let fact = fact(me, o)?;
                    me.t.ctx.push(fact);
                    let (o, q, x, ty) = (me.t.shift(o, 1)?, me.t.var(0)?, me.t.at(x)?, me.t.at(ty1)?);
                    let (y, first) = (me.t.apply(x, &[o, q])?, me.last(to, o)?.unwrap());
                    let proof = me.adds_from(first, dest, y, ty, deep + 1)?;
                    me.t.leave(proof)
                })
            })?;
            me.t.apply(proof, &[same])
        })
    }

    /// The same behind an arm that stands in several places: `None` goes on with `n`, and `Some(r)` is the result.
    pub(super) fn adds_or_shared(&mut self, to: &Dest, dest: &Dest, x: Local, option: Local, ty: Local, n: Local) -> Result<Local> {
        let whole = self.t.call("or_shared", &[ty, x, n])?;
        let (first, last) = (self.last(to, x)?, self.last(dest, whole)?);
        self.later_claim(first, last, |me| {
            let (ty1, n1, option1) = (me.t.name(ty)?, me.t.name(n)?, me.t.name(option)?);
            let whole = |me: &mut Self, o: Local| -> Result<Local> { let (ty, n) = (me.t.at(ty1)?, me.t.at(n1)?); me.t.call("or_shared", &[ty, o, n]) };
            let goal = me.goal(option1, |me, o| {
                let y = whole(me, o)?;
                let (a, b) = (me.last(to, o)?.unwrap(), me.last(dest, y)?.unwrap());
                me.t.call("All_add", &[a, b])
            })?;
            me.split_on(&goal, x, option, 0, &mut |me, o, deep| {
                let option = me.t.at(option1)?;
                me.each_case(&goal, o, option, deep, &mut |me, o, deep| {
                    let (y, first, ty) = (whole(me, o)?, me.last(to, o)?.unwrap(), me.t.at(ty1)?);
                    me.adds_from(first, dest, y, ty, deep + 1)
                })
            })
        })
    }

    // Claims.

    /// `λ x: ty. …`, as a function of the things that claims start from. `make` finds them in [Reader::base].
    fn goal(&mut self, ty: Fun, make: impl FnOnce(&mut Self, Local) -> Result<Local>) -> Result<Goal> {
        let (base, mut count) = (self.base, 0);
        for k in 0..KINDS.len() {
            if base[k].is_none() { continue }
            let thing = self.t.global_id(self.thing.unwrap())?;
            self.t.ctx.push(thing);
            let v = self.t.var(0)?;
            (self.base[k], count) = (Some(self.t.name(v)?), count + 1);
        }
        let ty = self.t.at(ty)?;
        self.t.ctx.push(ty);
        let x = self.t.var(0)?;
        let mut says = make(self, x)?;
        self.base = base;
        for _ in 0..=count { says = self.t.leave(says)?; }
        Ok(Goal { says: self.t.name(says)?, pass: None })
    }

    /// The claim for the things that it starts from here, as a function of the value.
    fn goal_here(&mut self, goal: &Goal) -> Result<Local> {
        let (goal, base) = (self.t.at(goal.says)?, self.base_now()?);
        let goal = self.t.apply(goal, &base.into_iter().flatten().collect::<Vec<_>>())?;
        let goal = self.t.el.a.beta(goal)?;
        self.t.copy(goal)
    }

    fn goal_of(&mut self, goal: &Goal, x: Local) -> Result<Local> {
        let goal = self.goal_here(goal)?;
        let says = self.t.apply(goal, &[x])?;
        let says = self.t.el.a.beta(says)?;
        self.t.copy(says)
    }

    /// The things that all claims here start from.
    fn base_now(&mut self) -> Result<Now> {
        let mut out = Now::default();
        for (x, of) in out.iter_mut().zip(self.base) { if let Some(of) = of { *x = Some(self.held(Key::Fun(of))?); } }
        Ok(out)
    }

    /// Those of them that matter: all, or the one that this is about.
    fn that_matter(&self) -> [bool; 6] { std::array::from_fn(|k| self.base[k].is_some() && self.about.is_none_or(|a| a == k)) }

    fn things_first(&mut self) -> Result<Local> { let only = self.that_matter(); self.first_of(only) }

    fn first_of(&mut self, only: [bool; 6]) -> Result<Local> {
        let mut from = self.base_now()?;
        for (x, keep) in from.iter_mut().zip(only) { if !keep { *x = None; } }
        self.table(&from)
    }

    /// Each of these things is a later one in a value of this type. One that isn't in it is as it was.
    fn all_later(&mut self, ty: Fun, only: [bool; 6]) -> Result<Goal> {
        self.goal(ty, |me, x| {
            let mut from = me.base_now()?;
            for (x, keep) in from.iter_mut().zip(only) { if !keep { *x = None; } }
            let (first, ty) = (me.table(&from)?, me.t.at(ty)?);
            let last = me.at_last_only(ty, &from, only)?.ok_or("`read`: something that prints isn't followed")?;
            let last = me.t.at(last)?;
            let last = me.t.apply(last, &[x])?;
            me.t.call("All_add", &[first, last])
        })
    }

    /// Note that these things are later ones, by `h: All_add(first, …)`.
    fn known_things(&mut self, parts: &[(Local, Ty)], only: [bool; 6], h: Local) -> Result<()> {
        let from = self.base_now()?;
        for &(x, t) in parts {
            let Ty::Thing(l) = t else { continue };
            let k = stops::kind_of(l);
            let (Some(before), true) = (from[k], only[k]) else { continue };
            let kind = self.t.global(KINDS[k])?;
            let proof = self.t.apply(h, &[kind])?;
            let known = Grown { from: self.t.name(before)?, to: self.t.name(x)?, proof: self.t.name(proof)? };
            self.grown.push(known);
        }
        Ok(())
    }

    fn unclear<T>(&mut self, x: Local) -> Result<T> {
        self.refuse(x, "if there isn't enough memory, what was printed until then has to be a beginning of what the function prints. So the rest may only add to it, and here nothing says that")
    }

    // Matches.

    /// Prove `goal(x)`.
    fn grown_in(&mut self, goal: &Goal, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let ty1 = self.t.name(ty)?;
        self.split_on(goal, x, ty, deep, &mut |me, x, deep| me.grown_at(goal, x, ty1, deep))
    }

    /// Prove `goal(x)`, where `then` proves it once `x` is no match any more.
    fn split_on(&mut self, goal: &Goal, x: Local, ty: Local, deep: usize, then: Then<Self>) -> Result<Local> {
        if deep > DEEP { return self.unclear(x) }
        let x = self.front(x)?;
        let Some(split) = self.split_of(x)? else { return then(self, x, deep) };
        // Things from before that are parts of a match on the same value.
        let mut before = vec![];
        for k in 0..KINDS.len() {
            let Some(t) = self.base_now()?[k] else { continue };
            let t = self.front(t)?;
            let Some(of) = self.split_of(t)? else { continue };
            if !self.is_same(of.on, split.on)? && !self.is_equal(of.on, split.on)? { continue }
            if let Some(shared) = self.same_extra(&of, &split)? { before.push((k, of, shared)); }
        }
        // Enters what the match on `o` is applied to. The things from before are for this `o`, too.
        let enter = |me: &mut Self, o: Local| -> Result<(Vec<Local>, Local)> {
            let (domains, y) = me.enter_match(&split, o)?;
            let o = me.t.shift(o, domains.len())?;
            for (k, of, shared) in &before {
                let t = me.with_extra(of, shared, o, domains.len())?;
                me.base[*k] = Some(me.t.name(t)?);
            }
            Ok((domains, y))
        };
        // For all `extra` that fit `o`.
        let on_ty = self.t.name(split.on_ty)?;
        let outer = self.goal(on_ty, |me, o| {
            let base = me.base;
            let (domains, y) = enter(me, o)?;
            let mut says = me.goal_of(goal, y)?;
            me.base = base;
            for a in domains.into_iter().rev() { me.t.ctx.pop(); says = me.t.put(N::Pi(a, says))?; }
            Ok(says)
        })?;
        let ty = self.t.name(ty)?;
        let arm: Then<Self> = &mut |me: &mut Self, o: Local, deep: usize| {
            let base = me.base;
            let (domains, y) = enter(me, o)?;
            let ty = me.t.at(ty)?;
            let mut proof = me.split_on(goal, y, ty, deep + 1, then)?;
            me.base = base;
            for _ in domains { proof = me.t.leave(proof)?; }
            Ok(proof)
        };
        // Whatever a value without a thing is, it is one of its constructors, and nobody has to know which. One with a thing
        // is opened until it is made by a constructor, or can't be opened.
        let mut only = self.that_matter();
        for (k, ..) in &before { only[*k] = false; }
        let proof = if self.has_thing(split.on_ty)? {
            self.split_on(&outer, split.on, split.on_ty, deep + 1, &mut |me, o, deep| { let ty = me.t.at(on_ty)?; me.each_known_case(&outer, o, ty, only, deep, arm) })?
        } else { self.each_case(&outer, split.on, split.on_ty, deep, arm)? };
        let extra = split.extra.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        self.t.apply(proof, &extra)
    }

    /// What `x` is a part of, if that is a match on something that isn't known.
    fn split_of(&mut self, x: Local) -> Result<Option<Split>> {
        let (parts, core) = self.core_of(x)?;
        let (N::Rec(id, _), args) = self.t.el.a.head_args(core) else { return Ok(None) };
        let Some(&family) = self.t.el.module.recursors.get(&id) else { return Ok(None) };
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        let shape = &self.t.el.module.families[&family];
        let at = params + 1 + shape.constructor_count() + shape.indices;
        if args.len() <= at { return Ok(None) }
        let on_ty = self.scrutinee(args[params])?;
        let head = self.t.put(self.t.el.a.get(self.head_of(core)))?;
        let before = self.t.apply(head, &args[..at])?;
        let extra = args[at + 1..].iter().map(|&x| self.t.name(x)).collect::<Result<Vec<_>>>()?;
        Ok(Some(Split { before: self.t.name(before)?, motive: self.t.name(args[params])?, on: args[at], on_ty, extra, parts }))
    }

    /// The match on `o`, with new entries for what it is applied to.
    fn enter_match(&mut self, split: &Split, o: Local) -> Result<(Vec<Local>, Local)> {
        let (motive, before) = (self.t.at(split.motive)?, self.t.at(split.before)?);
        let (mut rest, mut y, mut domains) = (self.t.apply(motive, &[o])?, self.t.apply(before, &[o])?, vec![]);
        for _ in &split.extra {
            rest = self.t.whnf(rest)?;
            let N::Pi(a, b) = self.t.el.a.get(rest) else { return Err(err("`read`: a match is applied to too much")) };
            self.t.ctx.push(a);
            domains.push(a);
            (rest, y) = (b, self.t.shift(y, 1)?);
            let v = self.t.var(0)?;
            y = self.t.apply(y, &[v])?;
        }
        Ok((domains, self.parted(&split.parts, y)?))
    }

    /// Where another match on the same value has what it is applied to: at the same place as `split` (its number), or it is
    /// the same for every value (nothing). None at all if it can't be about another value.
    fn same_extra(&mut self, of: &Split, split: &Split) -> Result<Option<Vec<Option<usize>>>> {
        if of.extra.is_empty() { return Ok(Some(vec![])) }
        let level = self.t.level();
        self.t.ctx.push(split.on_ty);
        let o = self.t.var(0)?;
        let (domains, _) = self.enter_match(split, o)?;
        let n = domains.len();
        let (o, motive) = (self.t.var(n)?, self.t.at(of.motive)?);
        let (mut rest, mut out) = (self.t.apply(motive, &[o])?, Some(vec![]));
        for (i, &x) in of.extra.iter().enumerate() {
            rest = self.t.whnf(rest)?;
            let N::Pi(a, b) = self.t.el.a.get(rest) else { out = None; break };
            let x = self.t.at(x)?;
            let mine = if !self.t.el.a.depends_on(a, n as u32, self.t.d)? { None } else {
                let Some(&there) = domains.get(i) else { out = None; break };
                let (there, y) = (self.t.shift(there, n - i)?, self.t.at(split.extra[i])?);
                if !self.is_same(there, a)? || !self.is_same(x, y)? { out = None; break }
                Some(i)
            };
            let v = match mine { Some(i) => self.t.var(n - 1 - i)?, None => x };
            rest = self.t.sub(b, v)?;
            out.as_mut().unwrap().push(mine);
        }
        self.t.ctx.truncate(level);
        Ok(out)
    }

    /// That match on `o`, where the last `n` entries are what the other one is applied to.
    fn with_extra(&mut self, of: &Split, shared: &[Option<usize>], o: Local, n: usize) -> Result<Local> {
        let y = self.t.at(of.before)?;
        let mut y = self.t.apply(y, &[o])?;
        for (&x, shared) in of.extra.iter().zip(shared) {
            let x = match shared { Some(i) => self.t.var(n - 1 - i)?, None => self.t.at(x)? };
            y = self.t.apply(y, &[x])?;
        }
        self.parted(&of.parts, y)
    }

    /// Prove `goal(x)` for a value with things in it that can't be opened, such as what a loop gives that can be left early.
    /// It is known of the value that its things are later ones, and so it is of what each constructor has. That is asked for
    /// `only` some things. The others are no longer the same ones in each case.
    fn each_known_case(&mut self, goal: &Goal, x: Local, ty: Local, only: [bool; 6], deep: usize, then: Then<Self>) -> Result<Local> {
        let made = matches!(self.t.el.a.head_of(x), N::Global(id, _) if self.t.el.module.built_by(id).is_some());
        if made { return then(self, x, deep) }
        let Some((ty, ctors)) = self.choice(ty)?.filter(|_| only.contains(&true)) else { return self.each_case(goal, x, ty, deep, then) };
        let named = self.t.name(ty)?;
        let claim = self.all_later(named, only)?;
        let known = self.grown_in(&claim, x, ty, deep + 1)?;
        // λ o. claim(o) → goal(o)
        self.t.ctx.push(ty);
        let o = self.t.var(0)?;
        let (c, g) = (self.goal_of(&claim, o)?, self.goal_of(goal, o)?);
        let g = self.t.shift(g, 1)?;
        let says = self.t.put(N::Pi(c, g))?;
        let motive = self.t.leave(says)?;
        let mut out = self.recursor_of(ty, motive)?;
        for (ctor, domains, us) in &ctors {
            let made = self.enter_arm(*ctor, domains, x, ty)?;
            let N::Id(_, _, made) = self.t.el.a.get(made) else { unreachable!() };
            let c = self.goal_of(&claim, made)?;
            self.t.ctx.push(c);
            let (made, h, n, mark) = (self.t.shift(made, 1)?, self.t.var(0)?, domains.len(), self.grown.len());
            let fields = (0..n).rev().map(|i| self.t.var(i + 1)).collect::<Result<Vec<_>>>()?;
            let parts = self.handed(domains, &fields, n + 1)?;
            self.known_things(&parts.into_iter().zip(us.iter().copied()).collect::<Vec<_>>(), only, h)?;
            let arm = then(self, made, deep + 1)?;
            self.grown.truncate(mark);
            let mut arm = self.t.leave(arm)?;
            for _ in domains { arm = self.t.leave(arm)?; }
            out = self.t.apply(out, &[arm])?;
        }
        self.t.apply(out, &[x, known])
    }

    /// Prove `goal(x)` for each constructor that `x` can be.
    fn each_case(&mut self, goal: &Goal, x: Local, ty: Local, deep: usize, then: Then<Self>) -> Result<Local> {
        if let N::Global(id, _) = self.t.el.a.head_of(x) && self.t.el.module.built_by(id).is_some() { return then(self, x, deep) }
        let ty = self.t.whnf(ty)?;
        let (N::Global(id, ls), params) = self.t.el.a.head_args(ty) else { return self.unclear(x) };
        let Some(family) = self.t.el.module.families.get(&id) else { return self.unclear(x) };
        // A struct is its fields, whatever it is.
        if family.eta { return then(self, x, deep) }
        if family.has_index() || !family.is_plain() { return self.unclear(x) }
        let (first, count) = (family.first_constructor(), family.constructor_count());
        // Where a value has others of its type in it, as a list has.
        let children: Vec<Vec<_>> = (0..count).map(|k| family.children_of(k)).collect();
        let mut out = self.recursor(id, ls, &params)?;
        let claims = self.goal_here(goal)?;
        out = self.t.apply(out, &[claims])?;
        for (k, children) in children.into_iter().enumerate() {
            let c = first + k as u32;
            let rest = self.t.el.a.fields(self.t.el.module, c, ls, &params)?;
            let mut rest = self.t.copy(rest)?;
            let made = self.t.put(N::Global(c, ls))?;
            let (mut made, mut count) = (self.t.apply(made, &params)?, 0);
            while let N::Pi(a, b) = self.t.el.a.get(rest) {
                self.t.ctx.push(a);
                let v = self.t.var(0)?;
                made = self.t.shift(made, 1)?;
                made = self.t.apply(made, &[v])?;
                (rest, count) = (b, count + 1);
            }
            let fields = count;
            for (i, (field, _)) in children.into_iter().enumerate() {
                let v = self.t.var(fields - 1 - field + i)?;
                let same = self.goal_of(goal, v)?;
                self.t.ctx.push(same);
                (made, count) = (self.t.shift(made, 1)?, count + 1);
            }
            let mut arm = then(self, made, deep + 1)?;
            for _ in 0..count { arm = self.t.leave(arm)?; }
            out = self.t.apply(out, &[arm])?;
        }
        self.t.apply(out, &[x])
    }

    /// Whether a value of this type can have a thing from outside in it.
    fn has_thing(&mut self, ty: Local) -> Result<bool> {
        if self.machine(ty)?.is_some() { return Ok(false) }
        if self.lent(ty)?.is_some() || self.is_thing(ty)? { return Ok(true) }
        let level = self.t.level();
        if let Some((_, ctors)) = self.choice(ty)? {
            for (_, domains, _) in ctors {
                for a in domains {
                    if self.has_thing(a)? { self.t.ctx.truncate(level); return Ok(true) }
                    self.t.ctx.push(a);
                }
                self.t.ctx.truncate(level);
            }
            return Ok(false)
        }
        let x = self.t.put(N::Triv(0))?;
        for (_, ty) in self.fields(ty, x)?.unwrap_or_default() { if self.has_thing(ty)? { return Ok(true) } }
        Ok(false)
    }

    // What stands there once no match is left.

    /// `goal(x)`, where `x` is no match.
    fn grown_at(&mut self, goal: &Goal, x: Local, ty: Fun, deep: usize) -> Result<Local> {
        let says = self.goal_of(goal, x)?;
        let (N::Global(claim, _), of) = self.t.el.a.head_args(says) else { return self.unclear(x) };
        // Each thing by itself, if the value says what it is.
        if claim == self.t.id("All_add") && let Some(proof) = self.each_grown(of[0], of[1], deep)? { return Ok(proof) }
        let (parts, core) = self.core_of(x)?;
        let (head, args) = self.t.el.a.head_args(core);
        if let N::Global(id, _) = head && (id == self.t.id("Loop::run") && args.len() == 4 || self.has_step(id)) {
            if !parts.is_empty() {
                // It is a claim about the whole, too.
                let core_ty = self.type_of_stuck(core)?;
                let of = self.t.name(core_ty)?;
                let whole = self.goal(of, |me, y| { let y = me.parted(&parts, y)?; me.goal_of(goal, y) })?;
                return self.grown_at(&Goal { pass: goal.pass.clone(), ..whole }, core, of, deep + 1)
            }
            if self.has_step(id) { return self.grown_by_equation(goal, id, x, &args, ty, deep) }
            return self.grown_by_loop(goal, [args[0], args[1], args[2], args[3]], deep)
        }
        if claim == self.t.id("Grows") { return self.grows(of[1], deep) }
        if claim == self.t.id("Pass::Keeps") && let Some(pass) = &goal.pass { return self.grown_in_pass(&Rc::clone(pass), &of, deep) }
        self.unclear(x)
    }

    /// `All_add(first, last)`, one thing after the other. Nothing if `last` is about a choice that isn't made yet.
    fn each_grown(&mut self, first: Local, last: Local, deep: usize) -> Result<Option<Local>> {
        let mut each = vec![];
        for kind in KINDS {
            let kind = self.t.global(kind)?;
            let (a, b) = (self.t.apply(first, &[kind])?, self.t.apply(last, &[kind])?);
            let (a, b) = (self.t.whnf(a)?, self.t.whnf(b)?);
            each.push((a, b, self.last_value(a)?, self.last_value(b)?));
        }
        let any = self.t.id("Last::any");
        let is_any = |me: &Self, x: Local| matches!(me.t.el.a.head_of(x), N::Global(id, _) if id == any);
        if each.iter().any(|&(a, b, x, y)| a != b && !is_any(self, b) && (x.is_none() || y.is_none())) { return Ok(None) }
        let lent = self.t.global("Lent")?;
        self.t.ctx.push(lent);
        let k = self.t.var(0)?;
        let (a, b) = (self.t.shift(first, 1)?, self.t.shift(last, 1)?);
        let (a, b) = (self.t.apply(a, &[k])?, self.t.apply(b, &[k])?);
        let one = self.t.call("Adds", &[a, b])?;
        let mut proofs = vec![self.t.leave(one)?];
        for (k, (a, b, x, y)) in each.into_iter().enumerate() {
            proofs.push(match (x, y) {
                _ if a == b => self.t.call("adds_self", &[a])?,
                (Some(_), Some(y)) => {
                    let about = self.about.replace(k);
                    let proof = self.grows(y, deep)?;
                    self.about = about;
                    proof
                }
                _ => self.t.put(N::Triv(0))?,
            });
        }
        self.t.call("each_thing", &proofs).map(Some)
    }

    /// The thing `x` in `is(Value::mk(…, x))`.
    fn last_value(&mut self, x: Local) -> Result<Option<Local>> {
        let (N::Global(id, _), of) = self.t.el.a.head_args(x) else { return Ok(None) };
        if id != self.t.id("Last::is") { return Ok(None) }
        let v = self.t.whnf(of[0])?;
        Ok(self.t.el.a.head_args(v).1.get(1).copied())
    }

    /// The things in a table, by their kind.
    fn first_things(&mut self, first: Local) -> Result<Now> {
        let mut out = Now::default();
        for (k, kind) in KINDS.iter().enumerate() {
            let kind = self.t.global(kind)?;
            let a = self.t.apply(first, &[kind])?;
            let a = self.t.whnf(a)?;
            out[k] = self.last_value(a)?;
        }
        Ok(out)
    }

    /// `Pass::Keeps(…, pass, …)`: the next state, or the result.
    fn grown_in_pass(&mut self, (keeps, gives): &(Goal, Goal), of: &[Local], deep: usize) -> Result<Local> {
        let [s, r, _, _, pass, ..] = of[..] else { return Err(err("`read`: a pass of a loop with other parts")) };
        let (N::Global(id, _), fields) = self.t.el.a.head_args(pass) else { return self.unclear(pass) };
        let x = *fields.last().ok_or("`read`: a pass without a value")?;
        if id == self.t.id("Done") { return self.grown_in(gives, x, r, deep + 1) }
        if id != self.t.id("Again") { return self.unclear(pass) }
        // `b.next`, for `b: Lower(m, s)`.
        let family = self.t.el.module.built_by(self.t.id("Lower::mk")).unwrap();
        let of = &fields[2..fields.len() - 1];
        let next = self.t.global_id(family + 2)?;
        let next = self.t.apply(next, &[&[s], of, &[x]].concat())?;
        self.grown_in(keeps, next, s, deep + 1)
    }

    /// `goal(l.run(start))`: each round keeps that the things are later ones.
    fn grown_by_loop(&mut self, goal: &Goal, [s, r, l, start]: [Local; 4], deep: usize) -> Result<Local> {
        let (only, s1, r1, l1) = (self.that_matter(), self.t.name(s)?, self.t.name(r)?, self.t.name(l)?);
        let keeps = self.all_later(s1, only)?;
        let begins = self.grown_in(&keeps, start, s, deep + 1)?;
        // One round, from any state.
        let mark = self.grown.len();
        self.t.ctx.push(s);
        let state = self.t.var(0)?;
        let known = self.goal_of(&keeps, state)?;
        self.t.ctx.push(known);
        let (state, h) = (self.t.var(1)?, self.t.var(0)?);
        let (s2, r2, l2) = (self.t.at(s1)?, self.t.at(r1)?, self.t.at(l1)?);
        let parts = self.parts(s2, state)?;
        self.known_things(&parts, only, h)?;
        let of = self.t.el.module.built_by(self.t.id("Loop::mk")).unwrap();
        let (measure, step) = (self.t.global_id(of + 2)?, self.t.global_id(of + 3)?);
        let m = self.t.apply(measure, &[s2, r2, l2])?;
        let pass = self.t.apply(step, &[s2, r2, l2, state])?;
        let pass_ty = self.t.call("Pass", &[s2, r2, m, state])?;
        let (m1, state1, pass_ty1) = (self.t.name(m)?, self.t.name(state)?, self.t.name(pass_ty)?);
        let says = self.goal(pass_ty1, |me, p| {
            let (s, r, m, state) = (me.t.at(s1)?, me.t.at(r1)?, me.t.at(m1)?, me.t.at(state1)?);
            let (next, gives) = (me.goal_here(&keeps)?, me.goal_here(goal)?);
            me.t.call("Pass::Keeps", &[s, r, m, state, p, next, gives])
        })?;
        let says = Goal { pass: Some(Rc::new((keeps.clone(), goal.clone()))), ..says };
        let round = self.grown_in(&says, pass, pass_ty, deep + 1)?;
        self.grown.truncate(mark);
        let round = self.t.leave(round)?;
        let round = self.t.leave(round)?;
        let (next, gives) = (self.goal_here(&keeps)?, self.goal_here(goal)?);
        self.t.call("Loop::rule", &[s, r, l, next, gives, round, start, begins])
    }

    /// `goal(f(…))` for a function that calls itself, by an equation about it that asks for nothing.
    fn grown_by_equation(&mut self, goal: &Goal, id: u32, x: Local, args: &[Local], ty: Fun, deep: usize) -> Result<Local> {
        let sources: Vec<_> = args.iter().map(|&a| self.t.src(a)).collect();
        for rule in self.rules.get(&id).cloned().unwrap_or_default() {
            let forms::Does::Same { f, both: false, .. } = rule.does else { continue };
            if rule.sums() || rule.args.len() != args.len() { continue }
            let Some(found) = self.applies(&rule, &sources)? else { continue };
            let Some(terms) = found.iter().map(|x| x.as_ref().map(|x| x.x)).collect::<Option<Vec<_>>>() else { continue };
            let env = self.filled(&found);
            let y = self.t.term(&Src { x: f, ..env })?;
            let proof = self.t.global_id(rule.id)?;
            let proof = self.t.apply(proof, &terms)?;
            let ty = self.t.at(ty)?;
            // `x == y`, so what holds of `y` holds of `x`.
            let (of, claims) = (self.grown_in(goal, y, ty, deep + 1)?, self.goal_here(goal)?);
            return self.t.call("grown_same", &[ty, claims, x, y, proof, of])
        }
        self.refuse(x, "this function calls itself, and nothing says that it only adds to what was printed. A theorem that it is equal to a loop does, if it is `register native`")
    }

    /// `Grows(t, u)`, where `t` is the thing that this is about.
    fn grows(&mut self, u: Local, deep: usize) -> Result<Local> {
        if deep > DEEP { return self.unclear(u) }
        let k = self.about.unwrap();
        let t = self.base_now()?[k].unwrap();
        if self.is_same(t, u)? { return self.t.call("grows_self", &[t]) }
        for known in self.grown.clone().into_iter().rev() {
            let to = self.t.at(known.to)?;
            if !self.is_same(to, u)? { continue }
            let (from, proof) = (self.t.at(known.from)?, self.t.at(known.proof)?);
            if self.is_same(from, t)? { return Ok(proof) }
        }
        let v = self.front(u)?;
        if v != u { return self.grows(v, deep + 1) }
        // The first one can be written in another way, too.
        let from = self.front(t)?;
        if self.is_same(from, u)? || self.is_equal(from, u)? { return self.t.call("grows_self", &[t]) }
        let (parts, x) = self.core_of(u)?;
        let (head, args) = self.t.el.a.head_args(x);
        if matches!(head, N::Global(id, _) if id == self.t.id("Thing::ask")) && parts.len() == 1 && args.len() == 2 {
            let (before, asked) = (self.grows(args[0], deep + 1)?, self.t.call("grows_asked", &args)?);
            return self.t.call("grows_trans", &[t, args[0], u, before, asked])
        }
        // A thing that was made again of its own parts.
        if let N::Global(id, _) = head && parts.is_empty() && self.t.el.module.built_by(id) == self.thing {
            let asked = self.front(args[1])?;
            if let (N::Global(id, _), of) = self.t.el.a.head_args(asked) && Some(id) == self.thing.map(|thing| thing + 3) { return self.grows(of[0], deep + 1) }
        }
        let opens = self.split_of(u)?.is_some() || matches!(head, N::Global(id, _) if id == self.t.id("Loop::run") || self.has_step(id));
        if !opens {
            let from = self.t.show(from);
            return self.refuse(u, &format!("if there isn't enough memory, what was printed until then has to be a beginning of what the function prints. So the rest may only add to `{from}`, and this isn't made from that"))
        }
        // It is a claim about the match, or about what the loop gives.
        let ty = self.type_of_stuck(x)?;
        let of = self.t.name(ty)?;
        let goal = self.goal(of, |me, y| { let (t, y) = (me.base_now()?[k].unwrap(), me.parted(&parts, y)?); me.t.call("Grows", &[t, y]) })?;
        self.grown_in(&goal, x, ty, deep + 1)
    }

    // Terms.

    fn head_of(&self, mut x: Local) -> Local {
        while let N::App(f, _) = self.t.el.a.get(x) { x = f; }
        x
    }

    /// What `x` is a part of, with the parts from the outermost to the innermost.
    fn core_of(&mut self, mut x: Local) -> Result<(Vec<Part>, Local)> {
        let mut parts = vec![];
        loop {
            let (part, of) = match self.t.el.a.head_args(x) {
                (N::Fst(y), args) if args.is_empty() => (Part::First, y),
                (N::Snd(y), args) if args.is_empty() => (Part::Second, y),
                (N::Global(id, _), args) if let Some(&(of, _)) = self.t.el.module.observations.get(&id) => {
                    let params = self.t.el.module.modes.get(&of).map_or(0, Vec::len);
                    if args.len() != params + 1 { break }
                    let head = self.t.put(self.t.el.a.get(self.head_of(x)))?;
                    let field = self.t.apply(head, &args[..params])?;
                    (Part::Field(self.t.name(field)?), args[params])
                }
                _ => break,
            };
            parts.push(part);
            x = of;
        }
        Ok((parts, x))
    }

    /// These parts of `x`.
    fn parted(&mut self, parts: &[Part], mut x: Local) -> Result<Local> {
        for part in parts.iter().rev() {
            x = match *part {
                Part::First => self.t.put(N::Fst(x))?,
                Part::Second => self.t.put(N::Snd(x))?,
                Part::Field(field) => { let field = self.t.at(field)?; self.t.apply(field, &[x])? }
            };
        }
        Ok(x)
    }

    /// The type of what can't be opened: a match, or a call.
    fn type_of_stuck(&mut self, x: Local) -> Result<Local> {
        let (head, args) = self.t.el.a.head_args(x);
        let (mut ty, given) = match head {
            N::Rec(id, _) if let Some(&family) = self.t.el.module.recursors.get(&id) => {
                let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
                let shape = &self.t.el.module.families[&family];
                let at = params + 1 + shape.constructor_count() + shape.indices;
                (self.t.apply(args[params], &args[at..=at])?, &args[at + 1..])
            }
            N::Global(id, _) => (self.type_of(id)?, &args[..]),
            _ => return self.unclear(x),
        };
        for &x in given {
            ty = self.t.whnf(ty)?;
            let N::Pi(_, b) = self.t.el.a.get(ty) else { return self.unclear(x) };
            ty = self.t.sub(b, x)?;
        }
        self.t.whnf(ty)
    }

    /// Whether both are what the same loop or call gives, written in two ways. That may take a few steps.
    fn is_equal(&mut self, x: Local, y: Local) -> Result<bool> {
        let (x_core, y_core) = (self.core_of(x)?.1, self.core_of(y)?.1);
        let head = |me: &Self, x: Local| if let N::Global(id, _) = me.t.el.a.head_of(x) { Some(id) } else { None };
        let (a, b) = (head(self, x_core), head(self, y_core));
        if a.is_none() || a != b { return Ok(false) }
        Ok(self.near(x, |me, x| Ok(me.t.el.a.attempt(me.t.el.module, x, y, false).is_ok()))?.unwrap_or(false))
    }

    fn is_same(&mut self, x: Local, y: Local) -> Result<bool> {
        if x == y { return Ok(true) }
        let (a, b) = (self.key(x)?, self.key(y)?);
        Ok(self.bare(a) == self.bare(b))
    }

    /// Whether this is opened no further.
    fn stays_closed(&self, id: u32) -> bool { id == self.t.id("Loop::run") || id == self.t.id("Thing::ask") || self.has_step(id) }

    /// Open `x` until its head is a constructor, or something that stands in the way: a match on something that isn't
    /// known, a loop, or a system call.
    fn front(&mut self, mut x: Local) -> Result<Local> {
        loop {
            self.t.el.a.tick(0)?;
            let (head, args) = self.t.el.a.head_args(x);
            let next = match head {
                N::Lam(..) if !args.is_empty() => self.t.el.a.beta(x)?,
                N::Global(id, _) if self.stays_closed(id) => return Ok(x),
                N::Global(id, _) if let Some(&(of, _)) = self.t.el.module.observations.get(&id) => {
                    let params = self.t.el.module.modes.get(&of).map_or(0, Vec::len);
                    if args.len() <= params { return Ok(x) }
                    let on = self.front(args[params])?;
                    let (made, fields) = self.t.el.a.head_args(on);
                    if matches!(made, N::Global(c, _) if self.t.el.module.built_by(c) == Some(of)) && self.t.el.module.families[&of].eta {
                        let field = fields[params + (id - of - 2) as usize];
                        self.t.apply(field, &args[params + 1..])?
                    } else {
                        let head = self.t.put(head)?;
                        let y = self.t.apply(head, &args[..params])?;
                        let y = self.t.apply(y, &[on])?;
                        return self.t.apply(y, &args[params + 1..])
                    }
                }
                N::Global(..) => {
                    let y = self.t.el.a.open_once(self.t.el.module, x)?;
                    let y = self.t.copy(y)?;
                    if y == x { return Ok(x) }
                    y
                }
                N::Rec(id, _) if let Some(&family) = self.t.el.module.recursors.get(&id) => {
                    let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
                    let shape = &self.t.el.module.families[&family];
                    let (eta, first, count) = (shape.eta, shape.first_constructor(), shape.constructor_count());
                    let at = params + 1 + count + shape.indices;
                    if args.len() <= at { return Ok(x) }
                    let on = self.front(args[at])?;
                    let (made, fields) = self.t.el.a.head_args(on);
                    let made = match made { N::Global(c, _) if self.t.el.module.built_by(c) == Some(family) => Some((c - first) as usize), _ => None };
                    let inputs = match made {
                        Some(k) => {
                            let mut inputs = fields[params..].to_vec();
                            let children = self.t.el.module.families[&family].children_of(k);
                            let (head, arm) = (self.t.put(head)?, args[params + 1 + k]);
                            let mut plain = true;
                            for (j, (field, _)) in children.into_iter().enumerate() {
                                let below = self.t.apply(head, &args[..at])?;
                                let part = inputs[field];
                                // What a recursion gives for a smaller part isn't followed.
                                plain &= !self.takes(arm, fields.len() - params + j)?;
                                inputs.push(self.t.apply(below, &[part])?);
                            }
                            plain.then_some((k, inputs))
                        }
                        None if eta => {
                            let ty = self.scrutinee(args[params])?;
                            Some((0, self.fields(ty, on)?.unwrap_or_default().into_iter().map(|f| f.0).collect()))
                        }
                        _ => None,
                    };
                    let Some((k, inputs)) = inputs else {
                        let head = self.t.put(head)?;
                        let y = self.t.apply(head, &args[..at])?;
                        let y = self.t.apply(y, &[on])?;
                        return self.t.apply(y, &args[at + 1..])
                    };
                    let y = self.t.apply(args[params + 1 + k], &inputs)?;
                    self.t.apply(y, &args[at + 1..])?
                }
                N::Fst(p) | N::Snd(p) => {
                    let first = matches!(head, N::Fst(_));
                    let on = self.front(p)?;
                    let y = if let N::Pair(_, a, b) = self.t.el.a.get(on) { if first { a } else { b } } else {
                        let y = self.t.put(if first { N::Fst(on) } else { N::Snd(on) })?;
                        return self.t.apply(y, &args)
                    };
                    self.t.apply(y, &args)?
                }
                N::J(_, base, proof) => {
                    let proof = self.t.whnf(proof)?;
                    if !matches!(self.t.el.a.get(proof), N::Refl(..)) { return Ok(x) }
                    self.t.apply(base, &args)?
                }
                _ => return Ok(x),
            };
            x = self.t.copy(next)?;
        }
    }
}
