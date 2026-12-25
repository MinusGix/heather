//! **The rest of a program only adds to what it has printed.** If the code of a program stops, since there is no more
//! memory, then what it had printed by then has to be a beginning of what it prints in the source. So the reader proves of
//! the source expression that is still to be read that each thing from outside is a later one in its value.
//!
//! This is about the source alone, and has no words in it: a list there can be longer than a word counts, and that is the
//! case in question. So it isn't read as code. The expression is opened step by step. For what a call inside gives with a
//! thing in it, it is proved once that this thing is a later one. Then that is known wherever the call stands, and nobody
//! opens it again. So the proof is as long as the program. Then there are only a few forms:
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

/// A value with things in it of which it is proved that they are later ones: `proof` says `claim(x)`. It is about `only` some.
#[derive(Clone)]
pub(super) struct Value { x: Fun, claim: Goal, proof: Fun, only: [bool; 6] }

/// A value of which an arm knows the constructor: `proof` says `x == made`.
#[derive(Clone, Copy)]
pub(super) struct Told { ty: Fun, x: Fun, made: Fun, proof: Fun }

/// A claim about a value.
#[derive(Clone)]
struct Goal {
    says: Fun,
    /// For the pass of a loop: what is claimed of the next state, and of the result. Then `says` is a function of the state
    /// that the round began with, too. A match on a part of it changes what the type of the pass says of it.
    pass: Option<Rc<(Goal, Goal)>>,
}

/// A part of a value: of a pair, or a field of a struct, which is a function.
#[derive(Clone, Copy)]
enum Part { First, Second, Field(Fun) }

/// Parts of `match on { … }(extra…)`, where nobody knows what `on` is.
struct Split { before: Fun, motive: Fun, on: Local, on_ty: Local, extra: Vec<Fun>, parts: Vec<Part> }

/// What goes on with a value once it is no match any more.
type Then<'a, R> = &'a mut dyn FnMut(&mut R, Local, usize) -> Result<Local>;

/// The things in the values of a type: none, or each says which one it is, or there is some thing.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Things { None, Named, Some }

/// Whether a value with a thing in it is looked for, while something is opened: not at all, or inside only.
#[derive(Clone, Copy, PartialEq)]
enum Seek { No, Outer, Inner }

/// How many steps it may take to find that two loops are the same one.
const SAME: usize = 1 << 20;

/// How deep a source expression may go. A recursion on data would go on for ever.
const DEEP: usize = 400;

impl Reader<'_, '_, '_> {
    /// `All_add(first, last(x))`, where `x: ty` leaves for `dest`.
    pub(super) fn adds(&mut self, first: Local, dest: &Dest, x: Local, ty: Local) -> Result<Local> { self.adds_from(first, dest, x, ty, 0) }

    fn adds_from(&mut self, first: Local, dest: &Dest, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let mut base = [None; 6];
        for (of, x) in base.iter_mut().zip(self.first_things(first)?) { if let Some(x) = x { *of = Some(self.t.name(x)?); } }
        let made = self.made_here()?;
        let before = (std::mem::replace(&mut self.base, base), self.about.take(), std::mem::take(&mut self.values_known), std::mem::replace(&mut self.values_made, made));
        let proof = self.adds_to(dest, x, ty, deep);
        (self.base, self.about, self.values_known, self.values_made) = before;
        proof
    }

    fn adds_to(&mut self, dest: &Dest, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let of = self.t.name(ty)?;
        let goal = self.goal(of, |me, y| {
            let (first, last) = (me.things_first()?, me.last(dest, y)?.unwrap());
            me.t.call("All_add", &[first, last])
        })?;
        self.claimed(&goal, x, ty, deep)
    }

    /// After a match on `on`, each arm only adds. `x` is what the whole gives, for any `e` with `on == e`.
    pub(super) fn adds_after(&mut self, to: &Dest, dest: &Dest, [on, on_ty, ty, same]: [Local; 4], x: Fun) -> Result<Local> {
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

    /// `λ x: ty. …`
    fn goal(&mut self, ty: Fun, make: impl FnOnce(&mut Self, Local) -> Result<Local>) -> Result<Goal> {
        let ty = self.t.at(ty)?;
        self.t.ctx.push(ty);
        let x = self.t.var(0)?;
        let says = make(self, x)?;
        let says = self.t.leave(says)?;
        Ok(Goal { says: self.t.name(says)?, pass: None })
    }

    fn goal_of(&mut self, goal: &Goal, x: Local) -> Result<Local> {
        let says = self.t.at(goal.says)?;
        let says = if goal.pass.is_some() { let state = self.began_with(x)?; self.t.apply(says, &[state, x])? } else { self.t.apply(says, &[x])? };
        let says = self.t.el.a.beta(says)?;
        self.t.copy(says)
    }

    /// `λ x: ty. goal(x)`, for a theorem that has the claim as an argument.
    fn claims_for(&mut self, goal: &Goal, ty: Fun) -> Result<Local> {
        if goal.pass.is_none() { return self.t.at(goal.says) }
        let ty = self.t.at(ty)?;
        self.t.ctx.push(ty);
        let x = self.t.var(0)?;
        let says = self.goal_of(goal, x)?;
        self.t.leave(says)
    }

    /// The state that a pass of a loop began with, by its type `Pass<S, R>(m, state)`.
    fn began_with(&mut self, x: Local) -> Result<Local> {
        let x = self.t.el.a.beta(x)?;
        let x = self.t.copy(x)?;
        let (head, args) = self.t.el.a.head_args(x);
        let of = if matches!(head, N::Global(id, _) if self.t.el.module.built_by(id).is_some()) { args } else {
            let ty = if let (N::Var(i), true) = (head, args.is_empty()) { let at = self.t.ctx.len() - 1 - i as usize; self.t.shift(self.t.ctx[at], i as usize + 1)? } else { self.type_of_stuck(x)? };
            let ty = self.t.whnf(ty)?;
            self.t.el.a.head_args(ty).1
        };
        of.get(3).copied().ok_or_else(|| err("`read`: a pass of a loop without its state"))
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

    /// Note which things are later ones, by `h: All_add(first, last)`, for the first ones of now.
    fn known_things(&mut self, says: Local, h: Local) -> Result<()> {
        let of = self.t.el.a.head_args(says).1;
        let (from, last) = (self.base_now()?, self.first_things(of[1])?);
        for (k, x) in last.into_iter().enumerate() {
            let (Some(before), Some(x)) = (from[k], x) else { continue };
            let (x, kind) = (self.front(x)?, self.t.global(KINDS[k])?);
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
        let (x, value) = self.front_to(x, Seek::Outer)?;
        if let Some(value) = value {
            let (x, ty) = (self.t.name(x)?, self.t.name(ty)?);
            return self.with_known(value, deep, &mut |me| { let (x, ty) = (me.t.at(x)?, me.t.at(ty)?); me.split_on(goal, x, ty, deep + 1, then) })
        }
        let (parts, core) = self.core_of(x)?;
        if let Some(known) = self.known_made(core)? {
            // `core == made`, so what holds of `made` holds of `core`.
            let of = self.goal(known.ty, |me, o| { let y = me.parted(&parts, o)?; me.goal_of(goal, y) })?;
            let (ty_of, made, is, says) = (self.t.at(known.ty)?, self.t.at(known.made)?, self.t.at(known.proof)?, self.t.at(of.says)?);
            let y = self.parted(&parts, made)?;
            let proof = self.split_on(goal, y, ty, deep + 1, then)?;
            return self.t.call("grown_same", &[ty_of, says, core, made, is, proof])
        }
        // A next state or a result has to be seen. Of anything else it is enough to know its things.
        if goal.pass.is_none() && self.known_value(core)?.is_some() { return then(self, x, deep) }
        let Some(split) = self.split_of(x)? else { return then(self, x, deep) };
        // For all that the match on `o` is applied to.
        let on_ty = self.t.name(split.on_ty)?;
        let outer = self.goal(on_ty, |me, o| {
            let (domains, y) = me.enter_match(&split, o)?;
            let mut says = me.goal_of(goal, y)?;
            for a in domains.into_iter().rev() { me.t.ctx.pop(); says = me.t.put(N::Pi(a, says))?; }
            Ok(says)
        })?;
        let ty = self.t.name(ty)?;
        let arm: Then<Self> = &mut |me: &mut Self, o: Local, deep: usize| {
            let (domains, y) = me.enter_match(&split, o)?;
            let ty = me.t.at(ty)?;
            let mut proof = me.split_on(goal, y, ty, deep + 1, then)?;
            for _ in domains { proof = me.t.leave(proof)?; }
            Ok(proof)
        };
        // Whatever a value without a thing is, it is one of its constructors, and nobody has to know which. One with a thing
        // is opened until it is made by a constructor, or can't be opened.
        let core = self.core_of(split.on)?.1;
        let proof = if self.known_made(core)?.is_some() || self.has_thing(split.on_ty)? && self.known_value(split.on)?.is_none() {
            self.split_on(&outer, split.on, split.on_ty, deep + 1, &mut |me, o, deep| { let ty = me.t.at(on_ty)?; me.each_known_case(&outer, o, ty, deep, arm) })?
        } else { self.each_known_case(&outer, split.on, split.on_ty, deep, arm)? };
        let extra = split.extra.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        self.t.apply(proof, &extra)
    }

    /// Prove first that the things of `value` are later ones, and then something that uses it.
    fn with_known(&mut self, value: Local, deep: usize, rest: &mut dyn FnMut(&mut Self) -> Result<Local>) -> Result<Local> {
        let ty = self.type_of_stuck(value)?;
        let (x, of, only) = (self.t.name(value)?, self.t.name(ty)?, self.that_matter());
        let claim = self.all_later(of, only)?;
        let known = self.claimed(&claim, value, ty, deep + 1)?;
        let says = self.goal_of(&claim, value)?;
        let mark = (self.grown.len(), self.values_known.len());
        self.t.ctx.push(says);
        let (says, h) = (self.t.shift(says, 1)?, self.t.var(0)?);
        self.known_things(says, h)?;
        let proof = self.t.name(h)?;
        self.values_known.push(Value { x, claim, proof, only });
        let proof = rest(self)?;
        self.grown.truncate(mark.0);
        self.values_known.truncate(mark.1);
        let proof = self.t.leave(proof)?;
        self.t.apply(proof, &[known])
    }

    /// Prove that the things of a value are later ones. They can be those that everything starts from. Then nobody opens it.
    fn claimed(&mut self, claim: &Goal, x: Local, ty: Local, deep: usize) -> Result<Local> {
        let says = self.goal_of(claim, x)?;
        let of = self.t.el.a.head_args(says).1;
        if self.is_there(&of)? && let Some(proof) = self.each_grown(of[0], of[1], deep)? { return Ok(proof) }
        self.grown_in(claim, x, ty, deep)
    }

    /// Values with things in them of which this arm knows what they are, by `value == made`.
    fn made_here(&mut self) -> Result<Vec<Told>> {
        let mut out = vec![];
        for at in 0..self.t.ctx.len() {
            let by = self.t.ctx.len() - at;
            let ty = self.t.shift(self.t.ctx[at], by)?;
            let N::Id(ty, x, made) = self.t.el.a.get(ty) else { continue };
            if !matches!(self.t.el.a.head_of(made), N::Global(id, _) if self.t.el.module.built_by(id).is_some()) || !self.has_thing(ty)? { continue }
            let proof = self.t.var(by - 1)?;
            out.push(Told { ty: self.t.name(ty)?, x: self.t.name(x)?, made: self.t.name(made)?, proof: self.t.name(proof)? });
        }
        Ok(out)
    }

    fn known_made(&mut self, x: Local) -> Result<Option<Told>> {
        for made in self.values_made.clone().into_iter().rev() {
            let y = self.t.at(made.x)?;
            if self.is_same(x, y)? { return Ok(Some(made)) }
        }
        Ok(None)
    }

    /// The claim about this value, if it is proved, and the proof.
    fn known_value(&mut self, x: Local) -> Result<Option<(Goal, Local)>> {
        let only = self.that_matter();
        for value in self.values_known.clone().into_iter().rev() {
            if only.iter().zip(&value.only).any(|(a, b)| *a && !b) { continue }
            let y = self.t.at(value.x)?;
            if self.is_same(x, y)? { return Ok(Some((value.claim, self.t.at(value.proof)?))) }
        }
        Ok(None)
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

    /// Prove `goal(x)` for each constructor of a value that can't be opened, such as what a loop gives that can be left early.
    /// It is known of the value that its things are later ones, and so it is of what each constructor has.
    fn each_known_case(&mut self, goal: &Goal, x: Local, ty: Local, deep: usize, then: Then<Self>) -> Result<Local> {
        if !self.has_thing(ty)? { return self.each_case(goal, x, ty, deep, then) }
        let made = matches!(self.t.el.a.head_of(x), N::Global(id, _) if self.t.el.module.built_by(id).is_some());
        if made { return then(self, x, deep) }
        let Some((ty, ctors)) = self.choice(ty)? else { return self.each_case(goal, x, ty, deep, then) };
        let (claim, known) = if let Some(known) = self.known_value(x)? { known } else {
            let (named, only) = (self.t.name(ty)?, self.that_matter());
            let claim = self.all_later(named, only)?;
            let known = self.claimed(&claim, x, ty, deep + 1)?;
            (claim, known)
        };
        // λ o. claim(o) → goal(o)
        self.t.ctx.push(ty);
        let o = self.t.var(0)?;
        let (c, g) = (self.goal_of(&claim, o)?, self.goal_of(goal, o)?);
        let g = self.t.shift(g, 1)?;
        let says = self.t.put(N::Pi(c, g))?;
        let motive = self.t.leave(says)?;
        let mut out = self.recursor_of(ty, motive)?;
        for (ctor, domains, _) in &ctors {
            let made = self.enter_arm(*ctor, domains, x, ty)?;
            let N::Id(_, _, made) = self.t.el.a.get(made) else { unreachable!() };
            let c = self.goal_of(&claim, made)?;
            self.t.ctx.push(c);
            let (made, c, h, mark) = (self.t.shift(made, 1)?, self.t.shift(c, 1)?, self.t.var(0)?, self.grown.len());
            self.known_things(c, h)?;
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
        let claims = self.t.at(goal.says)?;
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
    fn has_thing(&mut self, ty: Local) -> Result<bool> { Ok(self.things_in(ty)? != Things::None) }

    /// Whether a value of this type has things in it, and the type says which ones they are.
    fn things_in(&mut self, ty: Local) -> Result<Things> {
        if self.machine(ty)?.is_some() { return Ok(Things::None) }
        if self.lent(ty)?.is_some() { return Ok(Things::Named) }
        if self.is_thing(ty)? { return Ok(Things::Some) }
        let (level, mut out) = (self.t.level(), Things::None);
        if let Some((_, ctors)) = self.choice(ty)? {
            for (_, domains, _) in ctors {
                for a in domains {
                    out = out.max(self.things_in(a)?);
                    self.t.ctx.push(a);
                }
                self.t.ctx.truncate(level);
            }
            return Ok(out)
        }
        let x = self.t.put(N::Triv(0))?;
        for (_, ty) in self.fields(ty, x)?.unwrap_or_default() { out = out.max(self.things_in(ty)?); }
        Ok(out)
    }

    // What stands there once no match is left.

    /// `goal(x)`, where `x` is no match.
    fn grown_at(&mut self, goal: &Goal, x: Local, ty: Fun, deep: usize) -> Result<Local> {
        let says = self.goal_of(goal, x)?;
        let (N::Global(claim, _), of) = self.t.el.a.head_args(says) else { return self.unclear(x) };
        if let (N::Global(id, _), args) = self.t.el.a.head_args(x) {
            // What it gives can be what the claim starts from.
            if claim == self.t.id("All_add") && self.is_there(&of)? && let Some(proof) = self.each_grown(of[0], of[1], deep)? { return Ok(proof) }
            if self.has_step(id) { return self.grown_by_equation(goal, id, x, &args, ty, deep) }
            if id == self.t.id("Loop::run") && args.len() == 4 { return self.grown_by_loop(goal, [args[0], args[1], args[2], args[3]], deep) }
        }
        if claim == self.t.id("Grows") { return self.grown_thing(of[1], deep) }
        if claim == self.t.id("Pass::Keeps") && let Some(pass) = &goal.pass { return self.grown_in_pass(&Rc::clone(pass), &of, deep) }
        // Each thing by itself, if the value says what it is.
        if claim == self.t.id("All_add") && let Some(proof) = self.each_grown(of[0], of[1], deep)? { return Ok(proof) }
        self.unclear(x)
    }

    /// Whether one of the things of `All_add(first, last)` is the same one at first and at last.
    fn is_there(&mut self, of: &[Local]) -> Result<bool> {
        let (first, last) = (self.first_things(of[0])?, self.first_things(of[1])?);
        for (a, b) in first.into_iter().zip(last) {
            let (Some(a), Some(b)) = (a, b) else { continue };
            let (a, b) = (self.front(a)?, self.front(b)?);
            if self.is_same(a, b)? || self.is_equal(a, b)? { return Ok(true) }
        }
        Ok(false)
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
        if each.iter().any(|&(a, b, x, y)| a != b && !is_any(self, b) && (x.is_none() || y.is_none())) {
            return Ok(None)
        }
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
        let known = self.t.shift(known, 1)?;
        self.known_things(known, h)?;
        let of = self.t.el.module.built_by(self.t.id("Loop::mk")).unwrap();
        let (measure, step) = (self.t.global_id(of + 2)?, self.t.global_id(of + 3)?);
        let m = self.t.apply(measure, &[s2, r2, l2])?;
        let pass = self.t.apply(step, &[s2, r2, l2, state])?;
        let pass_ty = self.t.call("Pass", &[s2, r2, m, state])?;
        let m = self.t.name(m)?;
        // λ state pass. …
        self.t.ctx.push(s2);
        let (s3, r3, m3, state) = (self.t.at(s1)?, self.t.at(r1)?, self.t.at(m)?, self.t.var(0)?);
        let any = self.t.call("Pass", &[s3, r3, m3, state])?;
        self.t.ctx.push(any);
        let (s4, r4, m4, state, p) = (self.t.at(s1)?, self.t.at(r1)?, self.t.at(m)?, self.t.var(1)?, self.t.var(0)?);
        let (next, gives) = (self.t.at(keeps.says)?, self.claims_for(goal, r1)?);
        let says = self.t.call("Pass::Keeps", &[s4, r4, m4, state, p, next, gives])?;
        let says = self.t.leave(says)?;
        let says = self.t.leave(says)?;
        let says = Goal { says: self.t.name(says)?, pass: Some(Rc::new((keeps.clone(), goal.clone()))) };
        let round = self.grown_in(&says, pass, pass_ty, deep + 1)?;
        self.grown.truncate(mark);
        let round = self.t.leave(round)?;
        let round = self.t.leave(round)?;
        let (next, gives) = (self.t.at(keeps.says)?, self.claims_for(goal, r1)?);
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
            let named = ty;
            let ty = self.t.at(ty)?;
            // `x == y`, so what holds of `y` holds of `x`.
            let (of, claims) = (self.grown_in(goal, y, ty, deep + 1)?, self.claims_for(goal, named)?);
            return self.t.call("grown_same", &[ty, claims, x, y, proof, of])
        }
        self.refuse(x, "this function calls itself, and nothing says that it only adds to what was printed. A theorem that it is equal to a loop does, if it is `register native`")
    }

    /// `Grows(t, u)`, where `t` is the thing that this is about.
    fn grows(&mut self, u: Local, deep: usize) -> Result<Local> {
        if let Some(proof) = self.already_grown(u)? { return Ok(proof) }
        let k = self.about.unwrap();
        let thing = self.t.global_id(self.thing.unwrap())?;
        let of = self.t.name(thing)?;
        let goal = self.goal(of, |me, y| { let t = me.base_now()?[k].unwrap(); me.t.call("Grows", &[t, y]) })?;
        self.grown_in(&goal, u, thing, deep + 1)
    }

    /// It is the same thing, or it is known to be a later one.
    fn already_grown(&mut self, u: Local) -> Result<Option<Local>> {
        let t = self.base_now()?[self.about.unwrap()].unwrap();
        if self.is_same(t, u)? { return self.t.call("grows_self", &[t]).map(Some) }
        // Both can be written in another way.
        let (from, to) = (self.front(t)?, self.front(u)?);
        for known in self.grown.clone().into_iter().rev() {
            let (x, y) = (self.t.at(known.from)?, self.t.at(known.to)?);
            if self.is_same(y, to)? && self.is_same(x, t)? { return self.t.at(known.proof).map(Some) }
        }
        if self.is_same(from, to)? || self.is_equal(from, to)? { return self.t.call("grows_self", &[t]).map(Some) }
        Ok(None)
    }

    /// The same once `u` can't be opened.
    fn grown_thing(&mut self, u: Local, deep: usize) -> Result<Local> {
        if let Some(proof) = self.already_grown(u)? { return Ok(proof) }
        let t = self.base_now()?[self.about.unwrap()].unwrap();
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
        let from = self.front(t)?;
        let from = self.t.show(from);
        self.refuse(u, &format!("if there isn't enough memory, what was printed until then has to be a beginning of what the function prints. So the rest may only add to `{from}`, and this isn't made from that"))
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
        let (a, b) = (self.made_by(x)?, self.made_by(y)?);
        if a.is_none() || a != b { return Ok(false) }
        let rest = self.t.el.a.allot(SAME);
        let found = self.t.el.a.attempt(self.t.el.module, x, y, false);
        self.t.el.a.give_back(rest);
        match found { Err(e) if e.message == "fuel" && rest == 0 => Err(e), found => Ok(found.is_ok()) }
    }

    /// The function that `x` waits for: with how many matches and parts around it.
    fn made_by(&mut self, mut x: Local) -> Result<Option<(u32, usize)>> {
        let mut around = 0;
        loop {
            let (parts, core) = self.core_of(x)?;
            around += parts.len();
            if let N::Global(id, _) = self.t.el.a.head_of(core) { return Ok(Some((id, around))) }
            let Some(split) = self.split_of(core)? else { return Ok(None) };
            (x, around) = (split.on, around + 1);
        }
    }

    fn is_same(&mut self, x: Local, y: Local) -> Result<bool> {
        if x == y { return Ok(true) }
        let (a, b) = (self.key(x)?, self.key(y)?);
        Ok(self.bare(a) == self.bare(b))
    }

    /// Whether this is opened no further.
    fn stays_closed(&self, id: u32) -> bool { id == self.t.id("Loop::run") || id == self.t.id("Thing::ask") || self.has_step(id) }

    /// Whether `x` is a match with things in it that are known, or that are those from before.
    fn is_from_before(&mut self, x: Local) -> Result<bool> {
        let Some(split) = self.split_of(x)? else { return Ok(false) };
        let on = self.front(split.on)?;
        if matches!(self.t.el.a.head_of(on), N::Global(id, _) if self.t.el.module.built_by(id).is_some()) { return Ok(false) }
        let ty = self.type_of_stuck(x)?;
        if self.things_in(ty)? != Things::Named { return Ok(false) }
        if self.known_value(x)?.is_some() { return Ok(true) }
        let (named, only) = (self.t.name(ty)?, self.that_matter());
        let claim = self.all_later(named, only)?;
        let says = self.goal_of(&claim, x)?;
        let of = self.t.el.a.head_args(says).1;
        self.is_there(&of)
    }

    /// Whether `x` is a call or a loop that gives something with a thing in it.
    fn gives_things(&mut self, x: Local) -> Result<bool> {
        let N::Global(id, _) = self.t.el.a.head_of(x) else { return Ok(false) };
        let module = self.t.el.module;
        if module.built_by(id).is_some() || module.observations.contains_key(&id) || module.families.contains_key(&id) || id == self.t.id("Thing::ask") { return Ok(false) }
        if !self.stays_closed(id) && self.t.el.a.open_once(module, x)? == x { return Ok(false) }
        let ty = self.type_of_stuck(x)?;
        Ok(self.things_in(ty)? == Things::Named)
    }

    /// Open `x` until its head is a constructor, or something that stands in the way: a match on something that isn't
    /// known, a loop, or a system call.
    fn front(&mut self, x: Local) -> Result<Local> { Ok(self.front_to(x, Seek::No)?.0) }

    /// The same. If there is a value with a thing in it inside, this comes to a stop there, with that value.
    /// One of which its things are known stays as it is.
    fn front_to(&mut self, mut x: Local, seek: Seek) -> Result<(Local, Option<Local>)> {
        let inner = if seek == Seek::No { seek } else { Seek::Inner };
        loop {
            self.t.el.a.tick(0)?;
            if seek != Seek::No && self.known_made(x)?.is_some() { return Ok((x, None)) }
            if seek == Seek::Inner && self.is_from_before(x)? { return Ok((x, if self.known_value(x)?.is_some() { None } else { Some(x) })) }
            if seek == Seek::Inner && self.gives_things(x)? { return Ok((x, if self.known_value(x)?.is_some() { None } else { Some(x) })) }
            let (head, args) = self.t.el.a.head_args(x);
            let next = match head {
                N::Lam(..) if !args.is_empty() => self.t.el.a.beta(x)?,
                N::Global(id, _) if self.stays_closed(id) => return Ok((x, None)),
                N::Global(id, _) if let Some(&(of, _)) = self.t.el.module.observations.get(&id) => {
                    let params = self.t.el.module.modes.get(&of).map_or(0, Vec::len);
                    if args.len() <= params { return Ok((x, None)) }
                    let (on, value) = self.front_to(args[params], inner)?;
                    let (made, fields) = self.t.el.a.head_args(on);
                    if value.is_none() && matches!(made, N::Global(c, _) if self.t.el.module.built_by(c) == Some(of)) && self.t.el.module.families[&of].eta {
                        let field = fields[params + (id - of - 2) as usize];
                        self.t.apply(field, &args[params + 1..])?
                    } else {
                        let head = self.t.put(head)?;
                        let y = self.t.apply(head, &args[..params])?;
                        let y = self.t.apply(y, &[on])?;
                        return Ok((self.t.apply(y, &args[params + 1..])?, value))
                    }
                }
                N::Global(..) => {
                    let y = self.t.el.a.open_once(self.t.el.module, x)?;
                    let y = self.t.copy(y)?;
                    if y == x { return Ok((x, None)) }
                    y
                }
                N::Rec(id, _) if let Some(&family) = self.t.el.module.recursors.get(&id) => {
                    let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
                    let shape = &self.t.el.module.families[&family];
                    let (eta, first, count) = (shape.eta, shape.first_constructor(), shape.constructor_count());
                    let at = params + 1 + count + shape.indices;
                    if args.len() <= at { return Ok((x, None)) }
                    let (on, value) = self.front_to(args[at], inner)?;
                    let (made, fields) = self.t.el.a.head_args(on);
                    let made = match made { N::Global(c, _) if self.t.el.module.built_by(c) == Some(family) => Some((c - first) as usize), _ => None };
                    let inputs = match made {
                        _ if value.is_some() => None,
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
                        let y = self.t.apply(y, &args[at + 1..])?;
                        // The match is a value itself.
                        if seek == Seek::Inner && value.is_none() { let ty = self.type_of_stuck(y)?; if self.things_in(ty)? == Things::Named && self.known_value(y)?.is_none() { return Ok((y, Some(y))) } }
                        return Ok((y, value))
                    };
                    let y = self.t.apply(args[params + 1 + k], &inputs)?;
                    self.t.apply(y, &args[at + 1..])?
                }
                N::Fst(p) | N::Snd(p) => {
                    let first = matches!(head, N::Fst(_));
                    let (on, value) = self.front_to(p, inner)?;
                    let y = if let (N::Pair(_, a, b), None) = (self.t.el.a.get(on), value) { if first { a } else { b } } else {
                        let y = self.t.put(if first { N::Fst(on) } else { N::Snd(on) })?;
                        return Ok((self.t.apply(y, &args)?, value))
                    };
                    self.t.apply(y, &args)?
                }
                N::J(_, base, proof) => {
                    let proof = self.t.whnf(proof)?;
                    if !matches!(self.t.el.a.get(proof), N::Refl(..)) { return Ok((x, None)) }
                    self.t.apply(base, &args)?
                }
                _ => return Ok((x, None)),
            };
            x = self.t.copy(next)?;
        }
    }
}
