//! The preconditions of a function, as code that tests them.
use super::*;
use native::Made;

/// The test of a precondition: which parameter it is, the proposition over the
/// plain values that the routine takes, its `Decide` dictionary, and the bit
/// that this computes.
#[derive(Clone, Copy)]
struct Test { param: usize, claim: Local, decision: Local, bit: Local }

impl Elab<'_, '_> {
    /// A term of type `GuardCode(a, f, n)`. A precondition is tested if it has a
    /// `Decide` instance that can be read as code.
    pub(super) fn guard(&mut self, [a, f, n]: [Local; 3], d: usize) -> Result<Local> {
        let mut tests = Reader::new(self, d)?.tests(a)?;
        let read = |el: &mut Self, tests: &[Test]| el.reading(d, |reader| reader.asking(a, f, tests));
        let made = match self.tried(|el| read(el, &tests))? {
            Ok(made) => made,
            Err(_) => {
                let mut good = vec![];
                for test in tests { if self.tried(|el| read(el, &[test]))?.is_ok() { good.push(test); } }
                tests = good;
                read(self, &tests)?
            }
        };
        Reader::new(self, d)?.guarded([a, f, n], &tests, made)
    }
}

impl Reader<'_, '_, '_> {
    /// The tests that there are for a function type, over the values that its
    /// routine takes, one after another.
    fn tests(&mut self, a: Local) -> Result<Vec<Test>> {
        let a = self.t.copy(a)?;
        let shape = self.shape(a)?;
        self.t.ctx = shape.us.iter().map(|&u| self.t.val(u)).collect::<Result<_>>()?;
        let mut values = (0..shape.us.len()).rev().map(|i| self.t.var(i)).collect::<Result<Vec<_>>>()?.into_iter();
        // The arguments as the function gets them, as far as the values say.
        let mut args: Vec<Option<Local>> = vec![];
        let mut tests = vec![];
        for (param, (&ty, us)) in shape.params.iter().zip(&shape.uses).enumerate() {
            let mut known = true;
            for (i, arg) in args.iter().rev().enumerate() { known &= arg.is_some() || !self.t.el.a.depends_on(ty, i as u32, self.t.d)?; }
            let nothing = self.t.put(N::Triv(0))?;
            let terms: Vec<_> = args.iter().map(|x| x.unwrap_or(nothing)).collect();
            let ty = if known { Some(self.over_terms(ty, &terms)?) } else { None };
            let mut mine = values.by_ref().take(us.len()).collect::<Vec<_>>().into_iter();
            args.push(match ty {
                Some(ty) if !us.is_empty() => self.rebuilt(ty, &mut mine)?,
                Some(ty) => {
                    if let Some(test) = self.test(param, ty)? { tests.push(test); }
                    None
                }
                None => None,
            });
        }
        Ok(tests)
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

    /// How to test a proposition, if there is an instance for that.
    fn test(&mut self, param: usize, claim: Local) -> Result<Option<Test>> {
        let ctx = self.t.ctx.iter().map(|&ty| (None, ty)).collect();
        let outer = std::mem::replace(self.t.el.ctx, ctx);
        let locals = std::mem::take(&mut self.t.el.locals);
        let sort = self.t.put(N::Sort(0))?;
        let found = self.t.el.tried(|el| {
            let c = el.tested(claim, sort, 0)?;
            let (_, decision) = el.claim(&c)?;
            Ok([decision, c.bit].map(|x| el.a.zonk(x)))
        });
        *self.t.el.ctx = outer;
        self.t.el.locals = locals;
        let Ok([decision, bit]) = found? else { return Ok(None) };
        let (decision, bit) = (decision?, bit?);
        Ok(Some(Test { param, claim, decision: self.t.copy(decision)?, bit: self.t.copy(bit)? }))
    }

    /// The code of the tests, as a function of one value after another.
    fn asking(&mut self, a: Local, f: Local, tests: &[Test]) -> Result<Made> {
        let (a, f) = (self.t.copy(a)?, self.t.copy(f)?);
        let us = self.shape(a)?.us;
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
    fn guarded(&mut self, [a, f, n]: [Local; 3], tests: &[Test], made: Made) -> Result<Local> {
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

        let boolean = self.t.global_id(self.boolean)?;
        let mut tested = vec![];
        for (i, _) in shape.uses.iter().enumerate().filter(|(_, us)| us.is_empty()) {
            let bit = self.t.el.module.families[&self.boolean].two_valued(tests.iter().any(|t| t.param == i));
            tested.push(self.t.global_id(bit)?);
        }
        let tested = self.t.list_of(boolean, &tested)?;
        let mut fields = vec![a, f, n, name, asks, code, needs, right, tested];

        // The last two are proofs. The constructor says of what.
        let mut ty = {
            let ty = self.t.el.module.db.borrow().decl_type(self.t.id("GuardCode::mk")).map_err(|_| "invalid guard")?;
            self.t.el.a.import(self.t.el.module, ty, 0, 0)?
        };
        ty = self.t.copy(ty)?;
        for at in 0..fields.len() + 2 {
            let N::Pi(goal, rest) = self.t.el.a.get(ty) else { return Err(err("`read`: a guard has two proofs")) };
            ty = rest;
            if at < 9 { continue }
            self.t.ctx.clear();
            let goal = self.over_terms(goal, &fields)?;
            fields.push(self.answers(&shape.uses, tests, goal, at == 9, &mut vec![], &mut vec![])?);
        }
        self.t.call("GuardCode::mk", &fields)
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

    /// The proof that the answer is yes if all preconditions hold, or that it is no
    /// if one doesn't. `given` has the parts of the arguments so far, and `held` the proofs.
    fn answers(&mut self, uses: &[Vec<Ty>], tests: &[Test], goal: Local, yes: bool, given: &mut Vec<Fun>, held: &mut Vec<Fun>) -> Result<Local> {
        let goal = self.t.whnf(goal)?;
        let at = held.len();
        if at == uses.len() {
            if !yes { return self.t.put(N::Triv(0)) }
            let given = given.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
            return self.all_yes(tests, &given, held)
        }
        if !yes && let Some(j) = tests.iter().position(|t| t.param == at) {
            let (_, parts) = self.t.el.a.head_args(goal);
            let [failed, passed] = parts[..] else { return Err(err("`read`: a tested precondition has two cases")) };
            let (failed, passed) = (self.t.copy(failed)?, self.t.copy(passed)?);
            let one = self.one_no(uses, tests, j, failed, given)?;
            let rest = self.enter(uses, tests, passed, yes, given, held)?;
            return self.t.call("Pair::mk", &[failed, passed, one, rest])
        }
        self.enter(uses, tests, goal, yes, given, held)
    }

    /// The same for a goal that begins with the next argument.
    fn enter(&mut self, uses: &[Vec<Ty>], tests: &[Test], goal: Local, yes: bool, given: &mut Vec<Fun>, held: &mut Vec<Fun>) -> Result<Local> {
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
        let mut out = self.answers(uses, tests, rest, yes, given, held)?;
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
    /// the precondition of test `j`, and `v` has the arguments after it.
    fn one_no(&mut self, uses: &[Vec<Ty>], tests: &[Test], j: usize, goal: Local, given: &[Fun]) -> Result<Local> {
        let level = self.t.level();
        let mut rest = goal;
        for _ in 0..3 {
            let goal = self.t.whnf(rest)?;
            let N::Pi(ty, more) = self.t.el.a.get(goal) else { return Err(err("`read`: a failed precondition has a proof and the later arguments")) };
            self.t.ctx.push(ty);
            rest = more;
        }
        let (no, v) = (self.t.var(2)?, self.t.var(1)?);
        let mut given = given.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        given.extend(self.unpaired(&uses[tests[j].param + 1..].concat(), v)?);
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
