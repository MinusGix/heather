//! The preconditions of a function, and the proofs inside of its arguments, as code that tests them.
use super::*;
use crate::{condition::Condition, instance::{Decided, Ways}};
use native::Made;
use std::cell::RefCell;

/// Something that a caller without proofs has to be right about: a precondition, or a
/// proof inside of an argument.
struct Claim {
    param: usize,
    /// The field of the argument that has the proof.
    field: Option<String>,
    /// The proposition over the plain values that the routine takes, or why there is none.
    says: std::result::Result<Local, &'static str>,
}

struct Claims {
    all: Vec<Claim>,
    /// The types of the plain values.
    values: Vec<Local>,
}

impl Claims {
    fn of(&self, param: usize) -> impl Iterator<Item = &Claim> { self.all.iter().filter(move |c| c.param == param) }
}

/// The test of a claim: its parameter, which one of its claims this is, the proposition
/// over the plain values, its `Decide` dictionary, and the bit that this computes.
#[derive(Clone, Copy)]
struct Test { param: usize, which: usize, claim: Local, decision: Local, bit: Local }

/// Gives a proof of a claim that a field makes.
type Prove<'p, R> = dyn FnMut(&mut R, Local, Option<&str>) -> Result<Local> + 'p;

/// What proves the claims about each parameter so far.
type Held = Vec<Vec<Fun>>;

/// What is proved about the arguments, one after another.
#[derive(Clone, Copy)]
enum About<'t> {
    /// The answer is yes if they are arguments of the function.
    Yes(&'t [Test]),
    /// The answer is no if one that is tested can't be.
    No(&'t [Test]),
    /// Whatever is passed for these is a value of the parameter's type.
    Open(&'t [bool]),
}

impl Elab<'_, '_> {
    /// A term of type `GuardCode(a, f, n)`. A parameter is tested if there is a way to
    /// decide each claim about it that can be read as code. With `wanted`, the parameter
    /// with this number has to be one of those. Messages use the `names` of the parameters.
    pub(super) fn guard(&mut self, [a, f, n]: [Local; 3], wanted: Option<usize>, names: &[String], d: usize) -> Result<Local> {
        let claims = Reader::new(self, d)?.claims(a)?;
        let class = self.library("std::core::bool", "Decide")?;
        let ways = RefCell::new(Ways::new(class));
        if let Some(wanted) = wanted {
            if claims.of(wanted).next().is_none() { return Err(err("`read`: this parameter has no proof to test")) }
            for at in 0..claims.all.len() {
                if claims.all[at].param != wanted { continue }
                self.way([a, f], &claims, at, &ways, names, d)?.map_err(|why| match &claims.all[at].field {
                    Some(field) => err(format!("the field `{field}`: {}", why.message)),
                    None => err(why.message),
                })?;
            }
        }
        // Mostly the first way to decide each of them has code.
        let first = self.tried(|el| {
            let tests = (0..claims.all.len()).map(|at| el.test(&claims, at, &ways, d)).collect::<Result<Vec<_>>>()?;
            Ok((el.asking([a, f], &tests, names, d)?, tests))
        })?;
        let (made, tests) = match first {
            Ok(found) => found,
            Err(_) => {
                let mut tests: Vec<Test> = vec![];
                for at in 0..claims.all.len() { if let Ok(test) = self.way([a, f], &claims, at, &ways, names, d)? { tests.push(test); } }
                // Half of the proofs in an argument don't make it one.
                let found: Vec<_> = tests.iter().map(|t| t.param).collect();
                tests.retain(|t| claims.of(t.param).count() == found.iter().filter(|&&p| p == t.param).count());
                (self.asking([a, f], &tests, names, d)?, tests)
            }
        };
        Reader::new(self, d)?.guarded([a, f, n], &tests, &claims, made)
    }

    fn asking(&mut self, [a, f]: [Local; 2], tests: &[Test], names: &[String], d: usize) -> Result<Made> { self.reading(d, |reader| reader.asking(a, f, tests, names)) }

    /// The first way to decide a claim that has code, or else what is wrong with the
    /// very first one.
    fn way(&mut self, on: [Local; 2], claims: &Claims, at: usize, ways: &RefCell<Ways>, names: &[String], d: usize) -> Result<std::result::Result<Test, Box<Error>>> {
        let mut first = None;
        loop {
            let mut more = false;
            let found = self.tried(|el| {
                let test = el.test(claims, at, ways, d)?;
                let why = match el.tried(|el| el.asking(on, &[test], names, d))? { Ok(_) => return Ok(test), Err(why) => why };
                // One of the decisions that it uses is to blame.
                let made = ways.borrow().untested();
                for one in made {
                    let part = el.test_of(claims, at, &one, d)?;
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

    /// The next way to decide a claim.
    fn test(&mut self, claims: &Claims, at: usize, ways: &RefCell<Ways>, d: usize) -> Result<Test> {
        let claim = claims.all[at].says.map_err(err)?;
        let found = self.over_values(claims, at, d, |el| {
            let sort = el.a.put(N::Sort(0))?;
            el.tested_by(claim, sort, 0, &mut |el, goal| el.next_way(goal, ways))
        })?;
        Ok(Test { claim, ..found })
    }

    /// One of the decisions that another one needs.
    fn test_of(&mut self, claims: &Claims, at: usize, one: &Decided, d: usize) -> Result<Test> {
        self.over_values(claims, at, d, |el| {
            let (_, args) = el.a.head_args(one.ty);
            el.by_instance(args[0], one.value, one.ty, 0)
        })
    }

    /// Find a condition over the plain values, and nothing else.
    fn over_values(&mut self, claims: &Claims, at: usize, d: usize, find: impl FnOnce(&mut Self) -> Result<Condition>) -> Result<Test> {
        let ctx = claims.values.iter().map(|&ty| (None, ty)).collect();
        let outer = (std::mem::replace(self.ctx, ctx), std::mem::take(&mut self.locals));
        let found = find(self).and_then(|c| { let (claim, decision) = self.claim(&c)?; Ok([claim, decision, c.bit]) });
        (*self.ctx, self.locals) = outer;
        let mut t = Terms::new(self, d)?;
        let [claim, decision, bit] = found?.map(|x| { let x = t.el.a.zonk(x)?; t.copy(x) });
        let param = claims.all[at].param;
        let which = claims.all[..at].iter().filter(|c| c.param == param).count();
        Ok(Test { param, which, claim: claim?, decision: decision?, bit: bit? })
    }
}

impl Reader<'_, '_, '_> {
    /// What a caller of a function of this type has to be right about. A parameter without
    /// claims can have any values.
    fn claims(&mut self, a: Local) -> Result<Claims> {
        let a = self.t.copy(a)?;
        let shape = self.shape(a)?;
        let values = shape.us.iter().map(|&u| self.t.val(u)).collect::<Result<Vec<_>>>()?;
        self.t.ctx = values.clone();
        let mut parts = vec![];
        for i in (0..values.len()).rev() { let v = self.t.var(i)?; parts.push(self.t.name(v)?); }
        let mut parts = parts.into_iter();
        // The arguments, from the values and from a variable for each proof.
        let (mut args, mut all): (Vec<Fun>, _) = (vec![], vec![]);
        for (param, (&ty, us)) in shape.params.iter().zip(&shape.uses).enumerate() {
            let terms = args.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
            let ty = self.over_terms(ty, &terms)?;
            let (level, before) = (self.t.level(), all.len());
            let mut mine = parts.by_ref().take(us.len()).collect::<Vec<_>>().into_iter();
            let made = self.built(ty, None, &mut mine, &mut |me, ty, field| {
                let says = me.over_first(ty, values.len())?.ok_or("it depends on a proof that comes before it");
                all.push(Claim { param, field: field.map(str::to_owned), says });
                me.t.ctx.push(ty);
                me.t.var(0)
            })?;
            args.push(match made {
                Some(x) => x,
                None => {
                    all.truncate(before);
                    all.push(Claim { param, field: None, says: Err("nothing says which values belong to an argument of this type") });
                    let ty = self.t.shift(ty, self.t.level() - level)?;
                    self.t.ctx.push(ty);
                    let x = self.t.var(0)?;
                    self.t.name(x)?
                }
            });
        }
        Ok(Claims { all, values })
    }

    /// The value of this type that has these parts. For each claim that the type makes
    /// about them, `proof` gives a proof, which can be one more entry of the context.
    /// Nothing if the type isn't a struct.
    fn built(&mut self, ty: Local, field: Option<&str>, parts: &mut dyn Iterator<Item = Fun>, proof: &mut Prove<'_, Self>) -> Result<Option<Fun>> {
        if self.machine(ty)?.is_some() || self.is_thing(ty)? { return Ok(parts.next()) }
        if self.parts_types(ty)?.is_empty() { let x = proof(self, ty, field)?; return self.t.name(x).map(Some) }
        if self.kept(ty)?.is_some() { return Ok(None) }
        let ty = self.t.whnf(ty)?;
        let (N::Global(id, ls), args) = self.t.el.a.head_args(ty) else { return Ok(None) };
        let Some(names) = self.t.el.module.families.get(&id).filter(|f| f.eta).map(|f| f.projections.clone()) else { return Ok(None) };
        // The constructor comes after the type.
        let mut rest = {
            let ty = self.t.el.module.db.borrow().decl_type(id + 1).map_err(|_| "invalid struct")?;
            self.t.el.a.import(self.t.el.module, ty, ls, 0)?
        };
        rest = self.t.copy(rest)?;
        for _ in &args { let N::Pi(_, more) = self.t.el.a.get(rest) else { return Ok(None) }; rest = more; }
        let mut made = args.into_iter().map(|x| self.t.name(x)).collect::<Result<Vec<_>>>()?;
        for name in &names {
            let N::Pi(ty, more) = self.t.el.a.get(rest) else { return Ok(None) };
            let before = made.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
            let ty = self.over_terms(ty, &before)?;
            let Some(x) = self.built(ty, Some(name), parts, proof)? else { return Ok(None) };
            made.push(x);
            rest = more;
        }
        let made = made.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        let mk = self.t.put(N::Global(id + 1, ls))?;
        let x = self.t.apply(mk, &made)?;
        self.t.name(x).map(Some)
    }

    /// The proofs in an argument, in the order in which `built` asks for them.
    fn proofs(&mut self, ty: Local, x: Local) -> Result<Vec<Local>> {
        if self.parts_types(ty)?.is_empty() { return Ok(vec![x]) }
        if self.machine(ty)?.is_some() || self.kept(ty)?.is_some() { return Ok(vec![]) }
        let mut out = vec![];
        for (x, ty) in self.fields(ty, x)?.unwrap_or_default() { out.extend(self.proofs(ty, x)?); }
        Ok(out)
    }

    /// A proposition over the first `count` entries of the context, if it doesn't need the others.
    fn over_first(&mut self, claim: Local, count: usize) -> Result<Option<Local>> {
        let claim = self.t.written(claim, &mut HashMap::default())?;
        let mut claim = self.taken_out(claim)?;
        for _ in count..self.t.level() {
            if self.t.el.a.depends_on(claim, 0, self.t.d)? { return Ok(None) }
            claim = self.t.without(claim)?;
        }
        Ok(Some(claim))
    }

    /// `x` with `value` in place of `Digit::mk(value, small).value`. What is closed can be
    /// large, so only the whole of it is looked at.
    pub(super) fn taken_out(&mut self, x: Local) -> Result<Local> {
        let x = if self.t.el.a.is_closed(x) { x } else {
            let node = self.t.el.a.get(x).map(|y, _| self.taken_out(y))?;
            self.t.put(node)?
        };
        let (N::Global(id, _), args) = self.t.el.a.head_args(x) else { return Ok(x) };
        let Some((family, field)) = self.t.el.module.projection(id) else { return Ok(x) };
        let family_params = self.t.el.module.families[&family].params.len();
        let [.., value] = args[..] else { return Ok(x) };
        if args.len() != family_params + 1 || !self.t.el.module.families[&family].eta { return Ok(x) }
        let value = self.t.el.a.beta(value)?;
        let (N::Global(mk, _), fields) = self.t.el.a.head_args(value) else { return Ok(x) };
        Ok(if mk == family + 1 { fields[family_params + field] } else { x })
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
        let (N::Global(id, _), given) = self.t.el.a.head_args(f) else { return self.refuse(f, "it has no name. Define the function first") };
        if given.iter().any(|&x| !self.t.el.a.is_closed(x)) { return self.refuse(f, "it is given something that isn't known here") }
        let types = given.iter().map(|&x| self.type_in_full(x)).collect::<Result<Vec<_>>>()?.join(", ");
        let suffix = if given.is_empty() { " asks".to_owned() } else { format!("<{types}> asks") };
        let name = self.named(id, &suffix)?;
        self.function(ty, asks, name)
    }

    fn type_in_full(&mut self, x: Local) -> Result<String> {
        let (head, args) = self.t.el.a.head_args(x);
        let mut out = match head {
            N::Global(id, _) => format!("{}::{}", self.t.el.module.origin(id).unwrap_or_default(), self.t.el.module.global_name(id)),
            _ => return Ok(self.t.show(x)),
        };
        if !args.is_empty() { out += &format!("<{}>", args.iter().map(|&a| self.type_in_full(a)).collect::<Result<Vec<_>>>()?.join(", ")); }
        Ok(out)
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
    fn guarded(&mut self, [a, f, n]: [Local; 3], tests: &[Test], claims: &Claims, made: Made) -> Result<Local> {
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

        let tested: Vec<_> = (0..shape.uses.len()).map(|i| tests.iter().any(|t| t.param == i)).collect();
        let open: Vec<_> = shape.uses.iter().enumerate().filter(|(_, us)| !us.is_empty()).map(|(i, _)| claims.of(i).next().is_none()).collect();
        let (tested, bits) = (self.bits(&tested)?, self.bits(&open)?);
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
                _ => About::Open(&open),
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
    /// parts of the ones so far, and `held` the proofs in them.
    fn about(&mut self, uses: &[Vec<Ty>], what: About, goal: Local, given: &mut Vec<Fun>, held: &mut Held) -> Result<Local> {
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
        let mut parts = self.unpaired(us, v)?.into_iter().map(|x| self.t.name(x)).collect::<Result<Vec<_>>>()?.into_iter();
        let x = self.built(ty, None, &mut parts, &mut |_, _, _| Err(err("`read`: a proof is missing")))?.ok_or_else(|| err("`read`: this type has other parts"))?;
        let x = self.t.at(x)?;
        let vals = self.t.vals(us)?;
        let same = self.t.refl(vals, v)?;
        let out = self.t.call("Exists::mk", &[ty, holds, x, same])?;
        self.t.leave(out)
    }

    /// The same for a goal that begins with the next argument.
    fn enter(&mut self, uses: &[Vec<Ty>], what: About, goal: Local, given: &mut Vec<Fun>, held: &mut Held) -> Result<Local> {
        let (level, count) = (self.t.level(), given.len());
        let goal = self.t.whnf(goal)?;
        let N::Pi(ty, mut rest) = self.t.el.a.get(goal) else { return Err(err("`read`: this function has another parameter")) };
        self.t.ctx.push(ty);
        let (x, inner) = (self.t.var(0)?, self.t.shift(ty, 1)?);
        let mut mine = vec![];
        for proof in self.proofs(inner, x)? { mine.push(self.t.name(proof)?); }
        if !uses[held.len()].is_empty() {
            for (part, _) in self.parts(inner, x)? { let part = self.t.name(part)?; given.push(part); }
            let goal = self.t.whnf(rest)?;
            let N::Pi(small, more) = self.t.el.a.get(goal) else { return Err(err("`read`: an argument that is passed has a size")) };
            self.t.ctx.push(small);
            rest = more;
        }
        held.push(mine);
        let mut out = self.about(uses, what, rest, given, held)?;
        held.pop();
        given.truncate(count);
        while self.t.level() > level { out = self.t.leave(out)?; }
        Ok(out)
    }

    fn all_yes(&mut self, tests: &[Test], given: &[Local], held: &[Vec<Fun>]) -> Result<Local> {
        let Some((last, before)) = tests.split_last() else {
            let (boolean, yes) = (self.t.global_id(self.boolean)?, self.joined(tests, given)?);
            return self.t.refl(boolean, yes)
        };
        let one = |me: &mut Self, t: &Test| -> Result<Local> {
            let (claim, decision, h) = (me.over_terms(t.claim, given)?, me.over_terms(t.decision, given)?, me.t.at(held[t.param][t.which])?);
            me.t.call("Decide::bit_of", &[claim, decision, h])
        };
        let mut out = one(self, last)?;
        for (i, test) in before.iter().enumerate().rev() {
            let (bit, rest, h) = (self.over_terms(test.bit, given)?, self.joined(&tests[i + 1..], given)?, one(self, test)?);
            out = self.t.call("all_yes", &[bit, rest, h, out])?;
        }
        Ok(out)
    }

    /// `¬T → (v: Vals(…)) → small_all(…)(v) → asks(…) == false`, where `T` is the precondition
    /// at `param`, and `v` has the arguments after it. For an argument that is passed, it is
    /// `(u: Vals(us)) → ¬Exists<T>(|x| put(x) == u) → …`. If the answer were yes, there would
    /// be a proof of all that is tested, and so of `T`, or such an `x`.
    fn one_no(&mut self, uses: &[Vec<Ty>], tests: &[Test], goal: Local, given: &[Fun], param: usize) -> Result<Local> {
        let (level, us) = (self.t.level(), &uses[param]);
        let mut rest = goal;
        for _ in 0..3 + usize::from(!us.is_empty()) {
            let goal = self.t.whnf(rest)?;
            let N::Pi(ty, more) = self.t.el.a.get(goal) else { return Err(err("`read`: a failed test has the values of the caller")) };
            self.t.ctx.push(ty);
            rest = more;
        }
        let mut all = given.iter().map(|&x| self.t.at(x)).collect::<Result<Vec<_>>>()?;
        let mut mine = vec![];
        if !us.is_empty() { let u = self.t.var(3)?; mine = self.unpaired(us, u)?; }
        all.extend(&mine);
        let v = self.t.var(1)?;
        all.extend(self.unpaired(&uses[param + 1..].concat(), v)?);
        let mine = mine.into_iter().map(|x| self.t.name(x)).collect::<Result<Vec<_>>>()?;
        let given = all.into_iter().map(|x| self.t.name(x)).collect::<Result<Vec<_>>>()?;
        let asks = |me: &mut Self, tests: &[Test]| { let given = given.iter().map(|&x| me.t.at(x)).collect::<Result<Vec<_>>>()?; Ok::<_, Box<Error>>((me.joined(tests, &given)?, given)) };

        let answer = asks(self, tests)?.0;
        let yes = { let yes = self.t.el.module.families[&self.boolean].two_valued(true); self.t.global_id(yes)? };
        let boolean = self.t.global_id(self.boolean)?;
        let is_yes = self.t.put(N::Id(boolean, answer, yes))?;
        self.t.ctx.push(is_yes);
        let mut yes = self.t.var(0)?;
        let mut proofs = vec![];
        for (i, test) in tests.iter().enumerate() {
            let later = &tests[i + 1..];
            let (rest, given) = asks(self, later)?;
            let mut mine = yes;
            if !later.is_empty() {
                let bit = self.over_terms(test.bit, &given)?;
                mine = self.t.call("first_yes", &[bit, rest, yes])?;
                yes = self.t.call("later_yes", &[bit, rest, yes])?;
            }
            if test.param != param { continue }
            let (claim, decision) = (self.over_terms(test.claim, &given)?, self.over_terms(test.decision, &given)?);
            proofs.push(self.t.call("Decide::bit_true", &[claim, decision, mine])?);
        }
        let mut proofs = proofs.into_iter();
        let mut next = || proofs.next().ok_or_else(|| err("`read`: a proof isn't tested"));
        let found = if us.is_empty() { next()? } else {
            let no = self.t.shift(self.t.ctx[level + 1], 4)?;
            let no = self.t.whnf(no)?;
            let N::Pi(exists, _) = self.t.el.a.get(no) else { return Err(err("`read`: this says that there is no value")) };
            let exists = self.t.whnf(exists)?;
            let (_, args) = self.t.el.a.head_args(exists);
            let [ty, holds] = args[..] else { return Err(err("`read`: this says that there is no value")) };
            let x = self.built(ty, None, &mut mine.into_iter(), &mut |_, _, _| next())?.ok_or_else(|| err("`read`: this type has other parts"))?;
            let (x, u, vals) = (self.t.at(x)?, self.t.var(4)?, self.t.vals(us)?);
            let same = self.t.refl(vals, u)?;
            self.t.call("Exists::mk", &[ty, holds, x, same])?
        };
        let no = self.t.var(3)?;
        let never = self.t.apply(no, &[found])?;
        let never = self.t.leave(never)?;
        let mut out = self.t.call("not_yes", &[answer, never])?;
        while self.t.level() > level { out = self.t.leave(out)?; }
        Ok(out)
    }
}
