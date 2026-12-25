//! Code that may stop, since it asks for more memory than a word can count.
//!
//! A reading says whether its code may ([Read::stops]). If it can't, its proof is one of `Reads`, as for any other
//! function. If it may, it is one of `Reads_or`, which has a claim about the things from outside at the point where the
//! code stops: that what was printed is a beginning of what is printed at last. For a function that is lent nothing
//! there is nothing to say (`anything`).
//!
//! What a thing is at last is a term of the source: in the value that leaves for a destination, or, if it isn't in
//! there, what it is where the code begins ([Dest::last]).
use super::*;

/// The things in scope now, by their number in `Lent`.
pub(super) type Now = [Option<Local>; 6];

/// The kinds of things, in the order of `Lent`. The reader knows no clock.
pub(super) const KINDS: [&str; 6] = ["Lent::output", "Lent::input", "Lent::errors", "Lent::disk", "Lent::clock", "Lent::memory"];

pub(super) fn kind_of(l: Lent) -> usize { match l { Lent::Output => 0, Lent::Input => 1, Lent::Errors => 2, Lent::Disk => 3, Lent::Memory => 5 } }

fn lent_of(k: usize) -> Lent { [Lent::Output, Lent::Input, Lent::Errors, Lent::Disk, Lent::Memory, Lent::Memory][k] }

impl Reader<'_, '_, '_> {
    /// What is said of the things from outside, if code stops that leaves with `x`.
    pub(super) fn claim(&mut self, dest: &Dest, x: Local) -> Result<Local> {
        let Some(last) = self.last(dest, x)? else { return self.t.global("anything") };
        self.t.call("Within", &[last])
    }

    /// What each thing is at last, if `x` leaves.
    pub(super) fn last(&mut self, dest: &Dest, x: Local) -> Result<Option<Local>> {
        let Some(last) = dest.last else { return Ok(None) };
        let last = self.t.at(last)?;
        self.t.apply(last, &[x]).map(Some)
    }

    /// The things in this scope.
    pub(super) fn now(&mut self, scope: &Scope) -> Result<Now> {
        let mut now = Now::default();
        for (at, k) in self.thing_at.clone() { if at < scope.size { now[k] = Some(self.held(self.placed[at])?); } }
        Ok(now)
    }

    /// `is(v)` for each thing, and `any` for a kind that there is none of.
    pub(super) fn table(&mut self, things: &Now) -> Result<Local> {
        let out = things.iter().enumerate().map(|(k, &x)| self.known_last(k, x)).collect::<Result<Vec<_>>>()?;
        self.t.call("lasts", &out)
    }

    fn known_last(&mut self, k: usize, thing: Option<Local>) -> Result<Local> {
        let Some(x) = thing else { return self.t.global("Last::any") };
        let v = self.thing_value(k, x)?;
        self.t.call("Last::is", &[v])
    }

    fn thing_value(&mut self, k: usize, x: Local) -> Result<Local> {
        let ty = self.t.ty(Ty::Thing(lent_of(k)))?;
        self.t.call("Value::mk", &[ty, x])
    }

    /// The things in `x`, and for the others what they are `now`. If `x` is a choice, that is `match x { … }`, so it has a
    /// name whichever constructor `x` is. Nothing for a thing that not every constructor has.
    fn things_of(&mut self, ty: Local, x: Local, now: &Now, only: [bool; 6]) -> Result<Now> {
        let mut out = *now;
        if self.machine(ty)?.is_some() { return Ok(out) }
        if let Some(Ty::Thing(l)) = self.lent(ty)? {
            if only[kind_of(l)] { out[kind_of(l)] = Some(self.fields(ty, x)?.unwrap()[0].0); }
            return Ok(out)
        }
        let Some((ty, ctors)) = self.choice(ty)? else {
            for (x, ty) in self.fields(ty, x)?.unwrap_or_default() { out = self.things_of(ty, x, &out, only)?; }
            return Ok(out)
        };
        // Which ones each constructor has, and whether it is another one than now.
        let (mut each, mut other) = ([true; 6], [false; 6]);
        for (_, domains, _) in &ctors {
            for &a in domains { self.t.ctx.push(a); }
            let fields = (0..domains.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
            let (now, things) = (self.moved(now, domains.len())?, self.things_in_fields(domains, &fields, now, only)?);
            for k in 0..KINDS.len() { each[k] &= things[k].is_some(); other[k] |= things[k] != now[k]; }
            for _ in domains { self.t.ctx.pop(); }
        }
        for k in 0..KINDS.len() {
            if !other[k] { continue }
            out[k] = None;
            if !each[k] { continue }
            let result = self.t.val(Ty::Thing(lent_of(k)))?;
            out[k] = Some(self.by_cases(ty, result, &ctors, x, |me, c, fields| Ok(me.things_in_fields(&ctors[c].1, fields, now, only)?[k].unwrap()))?);
        }
        Ok(out)
    }

    /// The things in the fields of a constructor, which are the last entries. `now` is from before them.
    fn things_in_fields(&mut self, domains: &[Local], fields: &[Local], now: &Now, only: [bool; 6]) -> Result<Now> {
        let n = domains.len();
        let mut out = self.moved(now, n)?;
        for (i, &a) in domains.iter().enumerate() {
            let a = self.t.shift(a, n - i)?;
            out = self.things_of(a, fields[i], &out, only)?;
        }
        Ok(out)
    }

    /// What the things are at last, as a function of a value of this type. `now` is over the present context.
    pub(super) fn at_last(&mut self, ty: Local, now: &Now) -> Result<Option<Fun>> { self.at_last_only(ty, now, [true; 6]) }

    /// The same for some kinds of things only. The others can be anything.
    pub(super) fn at_last_only(&mut self, ty: Local, now: &Now, only: [bool; 6]) -> Result<Option<Fun>> {
        if !self.loud { return Ok(None) }
        self.t.ctx.push(ty);
        let (ty, x, now) = (self.t.shift(ty, 1)?, self.t.var(0)?, self.moved(now, 1)?);
        let things = self.things_of(ty, x, &now, only)?;
        let mut out = vec![];
        for (k, &thing) in things.iter().enumerate() {
            // Only some constructors have it: `match x { a => is(…), b => any }`.
            out.push(if thing.is_none() && only[k] && let Some((ty, ctors)) = self.choice(ty)? && ctors.iter().any(|c| c.2.iter().any(|t| matches!(t, Ty::Thing(l) if kind_of(*l) == k))) {
                let last = self.t.global("Last")?;
                self.by_cases(ty, last, &ctors, x, |me, c, fields| { let thing = me.things_in_fields(&ctors[c].1, fields, &now, only)?[k]; me.known_last(k, thing) })?
            } else { self.known_last(k, thing)? });
        }
        let table = self.t.call("lasts", &out)?;
        let out = self.t.leave(table)?;
        self.t.name(out).map(Some)
    }

    /// The same things, with more in the context.
    fn moved(&mut self, now: &Now, by: usize) -> Result<Now> {
        let mut out = Now::default();
        for (y, x) in out.iter_mut().zip(now) { if let Some(x) = x { *y = Some(self.t.shift(*x, by)?); } }
        Ok(out)
    }

    /// The claim, if there is code that may stop.
    pub(super) fn claim_if(&mut self, stops: bool, dest: &Dest, x: Local) -> Result<Local> { if stops { self.claim(dest, x) } else { Ok(x) } }

    /// What the things are at last for a value with an arm that stands in several places: `None` goes to that arm, and
    /// then they are as before. `Some(r)` leaves with `r`.
    pub(super) fn last_shared(&mut self, option: Local, scope: &Scope, dest: &Dest) -> Result<Option<Fun>> {
        if dest.last.is_none() { return Ok(None) }
        let now = self.now(scope)?;
        let (ty, ctors) = self.choice(option)?.ok_or("`read`: an arm in several places without an `Option`")?;
        let lasts = self.t.global("Lasts")?;
        let out = self.by_choice(ty, lasts, &ctors, |me, _, fields| match fields.last() {
            Some(&r) => Ok(me.last(dest, r)?.unwrap()),
            None => me.table(&now),
        })?;
        self.t.name(out).map(Some)
    }

    /// A proof of `Reads_or`, from that or from one of `Reads`. `of` is what both are about: the program, the ways, the
    /// scope, the code, the values and what the code leaves with.
    pub(super) fn or(&mut self, stops: bool, of: [Local; 6], claim: Local, proof: Local) -> Result<Local> {
        if stops { return Ok(proof) }
        let [p, ways, ts, code, env, r] = of;
        self.t.call("or_never_asks", &[p, ways, ts, code, env, r, claim, proof])
    }

    /// The same for the code of an arm.
    pub(super) fn arm_or(&mut self, read: &Read, dest: &Dest, scope: &Scope) -> Result<Local> {
        let (p, env, r) = (self.program()?, self.t.at(scope.env)?, self.t.at(read.left)?);
        let (proof, x) = (self.t.at(read.proof)?, self.t.at(read.value)?);
        let claim = self.claim(dest, x)?;
        self.or(read.stops, [p, dest.ways, scope.ts, read.code, env, r], claim, proof)
    }

    /// `λ w h. h`: the same is said before and after.
    pub(super) fn same_claim(&mut self, claim: Local) -> Result<Local> {
        let outside = self.t.global("Owning::InHeap::Outside")?;
        self.t.ctx.push(outside);
        let (claim, w) = (self.t.shift(claim, 1)?, self.t.var(0)?);
        let says = self.t.apply(claim, &[w])?;
        self.t.ctx.push(says);
        let h = self.t.var(0)?;
        let h = self.t.leave(h)?;
        self.t.leave(h)
    }

    /// If the first part stops with this claim, so does the whole with that. `adds` proves that the rest only adds.
    pub(super) fn later_claim(&mut self, first: Option<Local>, last: Option<Local>, adds: impl FnOnce(&mut Self) -> Result<Local>) -> Result<Local> {
        let (Some(first), Some(last)) = (first, last) else { let claim = self.t.global("anything")?; return self.same_claim(claim) };
        let adds = adds(self)?;
        self.t.call("within_later", &[first, last, adds])
    }

    /// The claim for a point where the code stops, with the values of `scope`, if it leaves with `x: ty` otherwise.
    pub(super) fn claimed_here(&mut self, dest: &Dest, x: Local, ty: Local, scope: &Scope) -> Result<Local> {
        let Some(last) = self.last(dest, x)? else { return self.t.put(N::Triv(0)) };
        let things = self.now(scope)?;
        let now = self.table(&things)?;
        let env = self.t.at(scope.env)?;
        let outside = self.t.call("Owning::InHeap::outside", &[scope.ts, env])?;
        let lent = self.t.global("Lent")?;
        self.t.ctx.push(lent);
        let (outside1, now1, k) = (self.t.shift(outside, 1)?, self.t.shift(now, 1)?, self.t.var(0)?);
        let (a, b) = (self.t.apply(outside1, &[k])?, self.t.apply(now1, &[k])?);
        let says = self.t.call("Up_to", &[a, b])?;
        let says = self.t.leave(says)?;
        let mut each = vec![says];
        for (k, x) in things.into_iter().enumerate() {
            each.push(match x { Some(x) => { let v = self.thing_value(k, x)?; self.t.call("up_to_now", &[v])? } None => self.t.put(N::Triv(0))? });
        }
        let here = self.t.call("each_thing", &each)?;
        let adds = self.adds(now, dest, x, ty)?;
        self.t.call("within_now", &[outside, now, last, here, adds])
    }

    /// The claim after a call of a routine that stops, and that is lent nothing: the things are as they are here.
    /// `λ w before. …`, from what the routine says.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn claimed_after(&mut self, returns: &Dest, gives: Local, _claim: Local, dest: &Dest, x: Local, ty: Local, scope: &Scope) -> Result<Local> {
        let here = self.claimed_here(dest, x, ty, scope)?;
        let outside = self.t.global("Owning::InHeap::Outside")?;
        self.t.ctx.push(outside);
        let (gives, w) = (self.t.shift(gives, 1)?, self.t.var(0)?);
        let before = self.t.call("Before", &[returns.ways, gives])?;
        let before = self.t.apply(before, &[w])?;
        let here = self.t.shift(here, 2)?;
        let out = self.t.lam(before, here)?;
        self.t.leave(out)
    }

    /// What a routine promises, for a function whose code may stop: `λ w h. …`, from the claim about its last value `x` to
    /// what was printed before (`Before`).
    pub(super) fn promised(&mut self, shape: &native::Shape, dest: &Dest, x: Local) -> Result<Local> {
        let of = |me: &mut Self, x: Local| -> Result<(Local, Local, Local)> {
            let r = me.out(dest, x)?;
            let before = me.t.call("Before", &[dest.ways, r])?;
            let claim = me.claim(dest, x)?;
            Ok((before, claim, me.t.global("Owning::InHeap::Outside")?))
        };
        // λ w h. a proof for each part that leaves.
        let one = |me: &mut Self, x: Local, us: &[Ty]| -> Result<Local> {
            let (before, claim, outside) = of(me, x)?;
            me.t.ctx.push(outside);
            let (claim, w) = (me.t.shift(claim, 1)?, me.t.var(0)?);
            let says = me.t.apply(claim, &[w])?;
            me.t.ctx.push(says);
            let (before, w, h) = (me.t.shift(before, 2)?, me.t.var(1)?, me.t.var(0)?);
            let mut rest = me.t.apply(before, &[w])?;
            let mut parts = vec![];
            for &u in us {
                rest = me.t.whnf(rest)?;
                let (_, both) = me.t.el.a.head_args(rest);
                let proof = if let Ty::Thing(l) = u {
                    let k = kind_of(l);
                    let kind = me.t.global(KINDS[k])?;
                    // `(a: Value) → w(k) == Some(a) → Earlier(a, v)`
                    let first = me.t.whnf(both[0])?;
                    let N::Pi(_, rest) = me.t.el.a.get(first) else { return Err(err("`read`: a thing without a promise")) };
                    let N::Pi(_, earlier) = me.t.el.a.get(rest) else { return Err(err("`read`: a thing without a promise")) };
                    let (_, sides) = me.t.el.a.head_args(earlier);
                    let v = me.t.without(sides[1])?;
                    let v = me.t.without(v)?;
                    let known = me.t.apply(h, &[kind])?;
                    me.t.call("since_last", &[kind, w, v, known])?
                } else { me.t.put(N::Triv(0))? };
                parts.push((both[0], both[1], proof));
                rest = both[1];
            }
            let mut out = me.t.put(N::Triv(0))?;
            for (a, b, proof) in parts.into_iter().rev() { out = me.t.call("Pair::mk", &[a, b, proof, out])?; }
            let out = me.t.leave(out)?;
            me.t.leave(out)
        };
        if !shape.choice { return one(self, x, &shape.ways[0]) }
        let (ty, ctors) = self.choice(shape.result)?.unwrap();
        self.t.ctx.push(ty);
        let y = self.t.var(0)?;
        let goal = {
            let (before, claim, outside) = of(self, y)?;
            self.t.ctx.push(outside);
            let (claim, before, w) = (self.t.shift(claim, 1)?, self.t.shift(before, 1)?, self.t.var(0)?);
            let (a, b) = (self.t.apply(claim, &[w])?, self.t.apply(before, &[w])?);
            let b = self.t.shift(b, 1)?;
            let says = self.t.put(N::Pi(a, b))?;
            self.t.ctx.pop();
            self.t.put(N::Pi(outside, says))?
        };
        let motive = self.t.leave(goal)?;
        let mut all = self.recursor_of(ty, motive)?;
        for (k, (ctor, domains, _)) in ctors.iter().enumerate() {
            let made = self.enter_arm(*ctor, domains, x, ty)?;
            let N::Id(_, _, made) = self.t.el.a.get(made) else { unreachable!() };
            let mut arm = one(self, made, &shape.ways[k])?;
            for _ in domains { arm = self.t.leave(arm)?; }
            all = self.t.apply(all, &[arm])?;
        }
        self.t.apply(all, &[x])
    }
}
