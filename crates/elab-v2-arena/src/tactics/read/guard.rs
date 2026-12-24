//! The preconditions of a function, as code that tests them.
use super::*;
use crate::{condition::Condition, instance::{Decided, Ways}};
use native::Made;
use std::cell::RefCell;

/// The test of a precondition: which parameter it is, the proposition over the
/// plain values that the routine takes, its `Decide` dictionary, and the bit
/// that this computes.
#[derive(Clone, Copy)]
struct Test { param: usize, claim: Local, decision: Local, bit: Local }

/// A precondition: which parameter it is, what it says, and the types of the plain
/// values that it is about.
type Claim = (usize, Local, Vec<Local>);

/// What is proved about the arguments, one after another.
#[derive(Clone, Copy)]
enum About<'t> {
    /// The answer is yes if all preconditions hold.
    Yes(&'t [Test]),
    /// The answer is no if a tested one doesn't.
    No(&'t [Test]),
    /// Whatever is passed for these is a value of the parameter's type.
    Open(&'t [bool]),
}

impl Elab<'_, '_> {
    /// A term of type `GuardCode(a, f, n)`. A precondition is tested if there is a
    /// way to decide it that can be read as code. With `wanted`, the parameter with
    /// this number has to be one of those. Messages use the `names` of the parameters.
    pub(super) fn guard(&mut self, [a, f, n]: [Local; 3], wanted: Option<usize>, names: &[String], d: usize) -> Result<Local> {
        let (claims, open) = Reader::new(self, d)?.claims(a)?;
        let class = self.library("std::core::bool", "Decide")?;
        let ways = RefCell::new(Ways::new(class));
        if let Some(wanted) = wanted {
            let claim = claims.iter().find(|c| c.0 == wanted).ok_or_else(|| err("`read`: this parameter isn't a precondition about what is passed"))?;
            self.way([a, f], claim, &ways, names, d)?.map_err(|why| err(why.message))?;
        }
        // Mostly the first way to decide each of them has code.
        let first = self.tried(|el| {
            let tests = claims.iter().map(|c| el.test(c, &ways, d)).collect::<Result<Vec<_>>>()?;
            Ok((el.asking([a, f], &tests, names, d)?, tests))
        })?;
        let (made, tests) = match first {
            Ok(found) => found,
            Err(_) => {
                let mut tests = vec![];
                for claim in &claims { if let Ok(test) = self.way([a, f], claim, &ways, names, d)? { tests.push(test); } }
                (self.asking([a, f], &tests, names, d)?, tests)
            }
        };
        Reader::new(self, d)?.guarded([a, f, n], &tests, &open, made)
    }

    fn asking(&mut self, [a, f]: [Local; 2], tests: &[Test], names: &[String], d: usize) -> Result<Made> { self.reading(d, |reader| reader.asking(a, f, tests, names)) }

    /// The first way to decide a precondition that has code, or else what is wrong
    /// with the very first one.
    fn way(&mut self, on: [Local; 2], claim: &Claim, ways: &RefCell<Ways>, names: &[String], d: usize) -> Result<std::result::Result<Test, Box<Error>>> {
        let mut first = None;
        loop {
            let mut more = false;
            let found = self.tried(|el| {
                let test = el.test(claim, ways, d)?;
                let why = match el.tried(|el| el.asking(on, &[test], names, d))? { Ok(_) => return Ok(test), Err(why) => why };
                // One of the decisions that it uses is to blame.
                let made = ways.borrow().untested();
                for one in made {
                    let part = el.test_of(claim, &one, d)?;
                    let good = el.tried(|el| el.asking(on, &[part], names, d))?.is_ok();
                    ways.borrow_mut().tested(one, good);
                    if !good { more = true; break }
                }
                Err(why)
            })?;
            match found {
                Ok(test) => return Ok(Ok(test)),
                Err(why) if more => { first.get_or_insert(why); }
                Err(why) => return Ok(Err(first.unwrap_or(why))),
            }
        }
    }

    /// The next way to decide a precondition.
    fn test(&mut self, claim: &Claim, ways: &RefCell<Ways>, d: usize) -> Result<Test> {
        let found = self.over_values(claim, d, |el, claim| {
            let sort = el.a.put(N::Sort(0))?;
            el.tested_by(claim, sort, 0, &mut |el, goal| el.next_way(goal, ways))
        })?;
        Ok(Test { claim: claim.1, ..found })
    }

    /// One of the decisions that another one needs.
    fn test_of(&mut self, claim: &Claim, one: &Decided, d: usize) -> Result<Test> {
        self.over_values(claim, d, |el, _| {
            let (_, args) = el.a.head_args(one.ty);
            el.by_instance(args[0], one.value, one.ty, 0)
        })
    }

    /// Find a condition over the plain values, and nothing else.
    fn over_values(&mut self, &(param, claim, ref values): &Claim, d: usize, find: impl FnOnce(&mut Self, Local) -> Result<Condition>) -> Result<Test> {
        let ctx = values.iter().map(|&ty| (None, ty)).collect();
        let outer = (std::mem::replace(self.ctx, ctx), std::mem::take(&mut self.locals));
        let found = find(self, claim).and_then(|c| { let (claim, decision) = self.claim(&c)?; Ok([claim, decision, c.bit]) });
        (*self.ctx, self.locals) = outer;
        let mut t = Terms::new(self, d)?;
        let [claim, decision, bit] = found?.map(|x| { let x = t.el.a.zonk(x)?; t.copy(x) });
        Ok(Test { param, claim: claim?, decision: decision?, bit: bit? })
    }
}

impl Reader<'_, '_, '_> {
    /// The preconditions of a function type that speak only of the values that its
    /// routine takes. Also for each argument that is passed whether all values are
    /// ones of its type.
    fn claims(&mut self, a: Local) -> Result<(Vec<Claim>, Vec<bool>)> {
        let a = self.t.copy(a)?;
        let shape = self.shape(a)?;
        self.t.ctx = shape.us.iter().map(|&u| self.t.val(u)).collect::<Result<_>>()?;
        let mut values = (0..shape.us.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?.into_iter();
        // The arguments as the function gets them, as far as the values say.
        let mut args: Vec<Option<Local>> = vec![];
        let mut claims = vec![];
        for (param, (&ty, us)) in shape.params.iter().zip(&shape.uses).enumerate() {
            let mut known = true;
            for (i, arg) in args.iter().rev().enumerate() { known &= arg.is_some() || !self.t.el.a.depends_on(ty, i as u32, self.t.d)?; }
            let nothing = self.t.put(N::Triv(0))?;
            let terms: Vec<_> = args.iter().map(|x| x.unwrap_or(nothing)).collect();
            let ty = if known { Some(self.over_terms(ty, &terms)?) } else { None };
            let mut mine = values.by_ref().take(us.len()).collect::<Vec<_>>().into_iter();
            args.push(match ty {
                Some(ty) if !us.is_empty() => self.rebuilt(ty, &mut mine)?,
                Some(ty) => { claims.push((param, ty, self.t.ctx.clone())); None }
                None => None,
            });
        }
        let open = shape.uses.iter().zip(&args).filter(|(us, _)| !us.is_empty()).map(|(_, x)| x.is_some()).collect();
        Ok((claims, open))
    }

    /// The value of this type that has these parts, if it has no others.
    fn rebuilt(&mut self, ty: Local, parts: &mut dyn Iterator<Item = Local>) -> Result<Option<Local>> {
        if self.machine(ty)?.is_some() { return Ok(parts.next()) }
        let ty = self.t.whnf(ty)?;
        let (N::Global(id, ls), mut args) = self.t.el.a.head_args(ty) else { return Ok(None) };
        let nothing = self.t.put(N::Triv(0))?;
        let Some(fields) = self.fields(ty, nothing)? else { return Ok(None) };
        for (_, ty) in fields {
            let Some(x) = self.rebuilt(ty, parts)? else { return Ok(None) };
            args.push(x);
        }
        // The constructor comes after the type.
        let mk = self.t.put(N::Global(id + 1, ls))?;
        Ok(Some(self.t.apply(mk, &args)?))
    }

    /// The code of the tests, as a function of one value after another.
    fn asking(&mut self, a: Local, f: Local, tests: &[Test], names: &[String]) -> Result<Made> {
        let (a, f) = (self.t.copy(a)?, self.t.copy(f)?);
        let native::Shape { us, uses, .. } = self.shape(a)?;
        // One name for each value. A record has several.
        self.t.names = names.iter().zip(&uses).flat_map(|(name, us)| (1..=us.len()).map(move |i| if us.len() == 1 { name.clone() } else { format!("{name}.{i}") })).collect();
        self.t.ctx = us.iter().map(|&u| self.t.val(u)).collect::<Result<_>>()?;
        let given = (0..us.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?;
        let mut asks = self.joined(tests, &given)?;
        let boolean = self.t.global_id(self.boolean)?;
        let mut ty = boolean;
        for i in (0..us.len()).rev() {
            let val = self.t.ctx[i];
            asks = self.t.leave(asks)?;
            ty = self.t.put(N::Pi(val, ty))?;
        }
        let N::Global(id, _) = self.t.el.a.get(f) else { unreachable!("it has native code") };
        let name = self.named(id, " asks")?;
        self.function(ty, asks, name)
    }

    /// The bits of some tests, joined.
    fn joined(&mut self, tests: &[Test], given: &[Local]) -> Result<Local> {
        let Some((last, tests)) = tests.split_last() else {
            let yes = self.t.el.module.families[&self.boolean].two_valued(true);
            return self.t.global_id(yes)
        };
        let mut out = self.over_terms(last.bit, given)?;
        for test in tests.iter().rev() {
            let bit = self.over_terms(test.bit, given)?;
            out = self.t.call("Bool::and", &[bit, out])?;
        }
        Ok(out)
    }

    /// Values of these types, out of the pairs that hold them.
    fn unpaired(&mut self, us: &[Ty], mut v: Local) -> Result<Vec<Local>> {
        let mut out = vec![];
        for (i, &u) in us.iter().enumerate() {
            let (a, b) = (self.t.val(u)?, self.t.vals(&us[i + 1..])?);
            out.push(self.t.call("Pair::fst", &[a, b, v])?);
            v = self.t.call("Pair::snd", &[a, b, v])?;
        }
        Ok(out)
    }

    /// The guard, from the code for the tests.
    fn guarded(&mut self, [a, f, n]: [Local; 3], tests: &[Test], open: &[bool], made: Made) -> Result<Local> {
        let (a, f, n) = (self.t.copy(a)?, self.t.copy(f)?, self.t.copy(n)?);
        let shape = self.shape(a)?;
        let mut made = [made.name, made.code, made.needs, made.right];
        for x in &mut made { *x = self.t.copy(*x)?; }
        let [name, code, needs, right] = made;

        let whole = self.t.vals(&shape.us)?;
        self.t.ctx = vec![whole];
        let v = self.t.var(0)?;
        let given = self.unpaired(&shape.us, v)?;
        let asks = self.joined(tests, &given)?;
        let asks = self.t.leave(asks)?;
        let right = self.right_for_all(&shape.us, whole, needs, right)?;

        let tested: Vec<_> = shape.uses.iter().enumerate().filter(|(_, us)| us.is_empty()).map(|(i, _)| tests.iter().any(|t| t.param == i)).collect();
        let (tested, bits) = (self.bits(&tested)?, self.bits(open)?);
        let mut fields = vec![a, f, n, name, asks, code, needs, right, tested];

        // The constructor says what is left to prove.
        let mut ty = {
            let ty = self.t.el.module.db.borrow().decl_type(self.t.id("GuardCode::mk")).map_err(|_| "invalid guard")?;
            self.t.el.a.import(self.t.el.module, ty, 0, 0)?
        };
        ty = self.t.copy(ty)?;
        for at in 0.. {
            let N::Pi(goal, rest) = self.t.el.a.get(ty) else { break };
            ty = rest;
            let what = match at {
                0..9 => continue,
                9 => About::Yes(tests),
                10 => About::No(tests),
                11 => { fields.push(bits); continue }
                _ => About::Open(open),
            };
            self.t.ctx.clear();
            let goal = self.over_terms(goal, &fields)?;
            fields.push(self.about(&shape.uses, what, goal, &mut vec![], &mut vec![])?);
        }
        self.t.call("GuardCode::mk", &fields)
    }

    fn bits(&mut self, bits: &[bool]) -> Result<Local> {
        let boolean = self.t.global_id(self.boolean)?;
        let bits = bits.iter().map(|&bit| { let id = self.t.el.module.families[&self.boolean].two_valued(bit); self.t.global_id(id) }).collect::<Result<Vec<_>>>()?;
        self.t.list_of(boolean, &bits)
    }

    /// `right` for all values together, from that for one after another.
    fn right_for_all(&mut self, us: &[Ty], whole: Local, needs: Local, right: Local) -> Result<Local> {
        let program = self.t.global("Program")?;
        let N::Lam(_, rest) = self.t.el.a.get(right) else { unreachable!() };
        let N::Lam(found, _) = self.t.el.a.get(rest) else { unreachable!() };
        self.t.ctx = vec![program, found];
        let p = self.t.var(1)?;
        let needs = self.t.apply(needs, &[p])?;
        self.t.ctx.extend([needs, whole]);
        let v = self.t.var(0)?;
        let given = self.unpaired(us, v)?;
        let small = self.small_all(us, &given)?;
        self.t.ctx.push(small);
        let (v, small) = (self.t.var(1)?, self.t.var(0)?);
        let (p, found, needs) = (self.t.var(4)?, self.t.var(3)?, self.t.var(2)?);
        let mut out = self.t.apply(right, &[p, found, needs])?;
        let given = self.unpaired(us, v)?;
        for i in 0..us.len() {
            let fits = self.fits_from(us, &given, i, 1, &[(small, i, us.len())])?;
            out = self.t.apply(out, &[given[i], fits])?;
        }
        while self.t.level() > 0 { out = self.t.leave(out)?; }
        Ok(out)
    }

    /// The proof of `goal`, which goes from argument to argument. `given` has the
    /// parts of the ones so far, and `held` the arguments themselves.
    fn about(&mut self, uses: &[Vec<Ty>], what: About, goal: Local, given: &mut Vec<Fun>, held: &mut Vec<Fun>) -> Result<Local> {
        let goal = self.t.whnf(goal)?;
        let at = held.len();
        if at == uses.len() {
            let About::Yes(tests) = what else { return self.t.put(N::Triv(0)) };
            let given = given.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
            return self.all_yes(tests, &given, held)
        }
        let two = match what {
            About::No(tests) => tests.iter().any(|t| t.param == at),
            About::Open(open) => !uses[at].is_empty() && open[uses[..at].iter().filter(|us| !us.is_empty()).count()],
            About::Yes(_) => false,
        };
        if !two { return self.enter(uses, what, goal, given, held) }
        let (_, parts) = self.t.el.a.head_args(goal);
        let [first, rest] = parts[..] else { return Err(err("`read`: a goal about a parameter has two parts")) };
        let (first, rest) = (self.t.copy(first)?, self.t.copy(rest)?);
        let one = match what {
            About::No(tests) => self.one_no(uses, tests, first, given, at)?,
            _ => self.any_value(&uses[at], first)?,
        };
        let more = self.enter(uses, what, rest, given, held)?;
        self.t.call("Pair::mk", &[first, rest, one, more])
    }

    /// `(v: Vals(us)) → Exists<T>(|x| put(x) == v)`.
    fn any_value(&mut self, us: &[Ty], goal: Local) -> Result<Local> {
        let N::Pi(vals, rest) = self.t.el.a.get(goal) else { return Err(err("`read`: this is about all values")) };
        self.t.ctx.push(vals);
        let rest = self.t.whnf(rest)?;
        let (_, args) = self.t.el.a.head_args(rest);
        let [ty, holds] = args[..] else { return Err(err("`read`: this says that there is a value")) };
        let (ty, holds, v) = (self.t.copy(ty)?, self.t.copy(holds)?, self.t.var(0)?);
        let mut parts = self.unpaired(us, v)?.into_iter();
        let x = self.rebuilt(ty, &mut parts)?.ok_or_else(|| err("`read`: this type has other parts"))?;
        let vals = self.t.vals(us)?;
        let same = self.t.refl(vals, v)?;
        let out = self.t.call("Exists::mk", &[ty, holds, x, same])?;
        self.t.leave(out)
    }

    /// The same for a goal that begins with the next argument.
    fn enter(&mut self, uses: &[Vec<Ty>], what: About, goal: Local, given: &mut Vec<Fun>, held: &mut Vec<Fun>) -> Result<Local> {
        let (level, count) = (self.t.level(), given.len());
        let goal = self.t.whnf(goal)?;
        let N::Pi(ty, mut rest) = self.t.el.a.get(goal) else { return Err(err("`read`: this function has another parameter")) };
        self.t.ctx.push(ty);
        let (x, inner) = (self.t.var(0)?, self.t.shift(ty, 1)?);
        if !uses[held.len()].is_empty() {
            for (part, _) in self.parts(inner, x)? { let part = self.t.name(part)?; given.push(part); }
            let goal = self.t.whnf(rest)?;
            let N::Pi(small, more) = self.t.el.a.get(goal) else { return Err(err("`read`: an argument that is passed has a size")) };
            self.t.ctx.push(small);
            rest = more;
        }
        let x = { let i = self.t.level() - 1 - level; self.t.var(i)? };
        let x = self.t.name(x)?;
        held.push(x);
        let mut out = self.about(uses, what, rest, given, held)?;
        held.pop();
        given.truncate(count);
        while self.t.level() > level { out = self.t.leave(out)?; }
        Ok(out)
    }

    fn all_yes(&mut self, tests: &[Test], given: &[Local], held: &[Fun]) -> Result<Local> {
        let Some((last, before)) = tests.split_last() else {
            let (boolean, yes) = (self.t.global_id(self.boolean)?, self.joined(tests, given)?);
            return self.t.refl(boolean, yes)
        };
        let one = |me: &mut Self, t: &Test| -> Result<Local> {
            let (claim, decision, h) = (me.over_terms(t.claim, given)?, me.over_terms(t.decision, given)?, me.t.at(held[t.param])?);
            me.t.call("decide_bit_of", &[claim, decision, h])
        };
        let mut out = one(self, last)?;
        for (i, test) in before.iter().enumerate().rev() {
            let (bit, rest, h) = (self.over_terms(test.bit, given)?, self.joined(&tests[i + 1..], given)?, one(self, test)?);
            out = self.t.call("both_yes", &[bit, rest, h, out])?;
        }
        Ok(out)
    }

    /// `¬T → (v: Vals(…)) → small_all(…)(v) → asks(…) == false`, where `T` is
    /// the precondition at `param`, and `v` has the arguments after it.
    fn one_no(&mut self, uses: &[Vec<Ty>], tests: &[Test], goal: Local, given: &[Fun], param: usize) -> Result<Local> {
        let (level, j) = (self.t.level(), tests.iter().position(|t| t.param == param).unwrap());
        let mut rest = goal;
        for _ in 0..3 {
            let goal = self.t.whnf(rest)?;
            let N::Pi(ty, more) = self.t.el.a.get(goal) else { return Err(err("`read`: a failed precondition has a proof and the later arguments")) };
            self.t.ctx.push(ty);
            rest = more;
        }
        let (no, v) = (self.t.var(2)?, self.t.var(1)?);
        let mut given = given.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        given.extend(self.unpaired(&uses[param + 1..].concat(), v)?);
        let given = &given;
        let (claim, decision) = (self.over_terms(tests[j].claim, given)?, self.over_terms(tests[j].decision, given)?);
        let mut out = self.t.call("decide_bit_of_not", &[claim, decision, no])?;
        for i in (0..=j).rev() {
            if i == j && j + 1 == tests.len() { continue }
            let (bit, rest) = (self.over_terms(tests[i].bit, given)?, self.joined(&tests[i + 1..], given)?);
            out = self.t.call(if i == j { "first_no" } else { "later_no" }, &[bit, rest, out])?;
        }
        while self.t.level() > level { out = self.t.leave(out)?; }
        Ok(out)
    }
}
