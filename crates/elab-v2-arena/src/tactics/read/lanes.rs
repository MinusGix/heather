//! Functions on lanes that no operation does as a whole. `λ a b => a < b && a != 0` is taken apart: the
//! lanes are compared twice, and `&&` puts the answers together. `std::data::lanes::apart` proves it.
use super::*;

/// The functions that give a function to lanes, and to how many of them at a time.
const GIVEN: [(&str, usize); 2] = [("Lanes::each", 1), ("Lanes::both", 2)];

/// The equations that do each lane on its own. They take what the function takes.
const ALONE: [(&str, &str); 3] = [("Lanes::each", "Lanes::apart::each_alone"), ("Lanes::both", "Lanes::apart::both_alone"), ("Lanes::together", "Lanes::apart::together_alone")];

/// A function that an operation does to all lanes at once: its first arguments are the same for all, and
/// the last one or two are in the lanes. `body` is the function's definition. The source says `a < b` with
/// what `<` means for words, which is the definition of `unsigned_lt_bit` and not its name.
pub(super) struct Done { f: u32, given: usize, parts: usize, body: Rule }

/// The theorem that takes an operation off, the types between its two halves, and the functions that it
/// is about.
type Last = (&'static str, Vec<Local>, Vec<Local>);

impl Reader<'_, '_, '_> {
    /// The equation that takes the last operation of `f` off, for `Lanes::each(f, x)` or
    /// `Lanes::both(f, x, y)`, where `args` are all arguments and `count` is 1 or 2.
    pub(super) fn apart(&mut self, count: usize, args: &[Local]) -> Result<Option<(Rc<Rule>, forms::Found)>> {
        let (inputs, result) = (&args[..count], args[count]);
        let (f, level) = (args[count + 2], self.t.level());
        for (i, &ty) in inputs.iter().enumerate() { let ty = self.t.shift(ty, i)?; self.t.ctx.push(ty); }
        let last = self.last_of(f, count, inputs);
        self.t.ctx.truncate(level);
        let Some((name, mids, functions)) = last? else { return Ok(None) };
        let result = if name.ends_with("same_one") || name.ends_with("of_two") && functions.is_empty() { None } else { Some(result) };
        let ways = if name.contains("chosen") { self.both_ways(count, args, &functions[1..])? } else { vec![] };
        let found = inputs.iter().copied().chain(mids).chain(result).chain([args[count + 1]]).chain(functions).chain(args[count + 3..].iter().copied()).chain(ways);
        let found = found.map(|x| Some(self.t.src(x))).collect();
        let rule = self.named_rule(name)?;
        Ok(Some((rule, found)))
    }

    /// What a choice has for a yes and for a no, in all lanes, and then why. `ways` are the functions.
    /// One that gives the same for each lane is that value in all lanes, since there are shorter ways to
    /// choose between something and 0.
    fn both_ways(&mut self, count: usize, args: &[Local], ways: &[Local]) -> Result<Vec<Local>> {
        let (inputs, result, n, lanes) = (&args[..count], args[count], args[count + 1], &args[count + 3..]);
        let ty = self.t.call("Lanes", &[result, n])?;
        let (mut values, mut whys) = (vec![], vec![]);
        for &f in ways {
            let mut body = f;
            for _ in 0..count { let N::Lam(_, b) = self.t.el.a.get(body) else { unreachable!() }; body = b; }
            let (value, why) = if let Some(c) = self.without_inputs(body, count)? {
                let known = [inputs, &[result, n, c], lanes].concat();
                (self.t.call("Lanes::all", &[result, n, c])?, self.t.call(if count == 1 { "Lanes::apart::known_of_one" } else { "Lanes::apart::known_of_two" }, &known)?)
            } else {
                let all = [inputs, &[result, n, f], lanes].concat();
                let x = self.t.call(if count == 1 { "Lanes::each" } else { "Lanes::both" }, &all)?;
                (x, self.t.refl(ty, x)?)
            };
            values.push(value);
            whys.push(why);
        }
        values.extend(whys);
        Ok(values)
    }

    /// The equation that does each lane on its own, for a function that no operation does. `args` are
    /// all arguments of `name`.
    pub(super) fn alone(&mut self, name: &str, args: &[Local]) -> Result<(Rc<Rule>, forms::Found)> {
        let &(_, rule) = ALONE.iter().find(|a| a.0 == name).unwrap();
        let found = args.iter().map(|&x| Some(self.t.src(x))).collect();
        Ok((self.named_rule(rule)?, found))
    }

    /// Lanes whose values are written out, each read on its own. `x` is `Lanes::mk(…, items, full)`.
    pub(super) fn made_of(&mut self, x: Local, w: Width, count: u64, line: &mut Line) -> Result<Held> {
        if let Some(held) = self.look(x)? { return Ok(held) }
        let (head, args) = self.t.el.a.head_args(x);
        let [a, n, mut items, full] = args[..] else { return Err(err("`read`: these lanes aren't written out")) };
        let (mut places, mut values, mut conses) = (vec![], vec![], vec![]);
        for _ in 0..count {
            items = self.t.whnf(items)?;
            let (cons, parts) = self.t.el.a.head_args(items);
            let [_, first, rest] = parts[..] else { return self.refuse(items, "the values of these lanes aren't written out one by one") };
            let e = self.t.exp(first);
            let held = self.value(&e, a, line)?;
            values.push(self.held(held.term)?);
            places.push((held.at[0], self.placed[held.at[0].0]));
            conses.push(cons);
            items = rest;
        }
        // The same lanes, with the values that are in registers.
        for (cons, &first) in conses.into_iter().zip(&values).rev() {
            let cons = self.t.put(cons)?;
            items = self.t.apply(cons, &[a, first, items])?;
        }
        let head = self.t.put(head)?;
        let x = self.t.apply(head, &[a, n, items, full])?;
        let row = self.t.tuple(&vec![Ty::Word(w); values.len()], &values)?;
        let w1 = self.t.width(w)?;
        let op = self.t.call("LaneOp::gather_lanes", &[w1])?;
        let op = self.t.call("Op::lanes", &[n, op])?;
        let proof = self.t.global("Form::lanes::made")?;
        let args = [n, w1, row, full].into_iter().map(|x| Ok(Reason::Is(self.t.name(x)?))).collect::<Result<Vec<_>>>()?;
        self.set(op, places, x, Ty::Lanes(count, w), (Reason::By(proof, args.into()), None), line)
    }

    /// The equation that says how answers are made from words, for answers that are written out.
    pub(super) fn answers_of(&mut self, x: Local, count: u64) -> Result<Option<(Rc<Rule>, forms::Found)>> {
        let (_, args) = self.t.el.a.head_args(x);
        let [_, n, items, full] = args[..] else { return Err(err("`read`: these lanes aren't written out")) };
        let Some(w) = Self::full_answers(count) else { return Ok(None) };
        let w = self.t.width(w)?;
        let found = [n, w, items, full].into_iter().map(|x| Some(self.t.src(x))).collect();
        Ok(Some((self.named_rule("Form::answers::made")?, found)))
    }

    /// The same for one answer `b` in all lanes.
    pub(super) fn same_answers(&mut self, n: Local, b: Local, count: u64) -> Result<Option<(Rc<Rule>, forms::Found)>> {
        let Some(w) = Self::full_answers(count) else { return Ok(None) };
        let w = self.t.width(w)?;
        let found = [n, w, b].into_iter().map(|x| Some(self.t.src(x))).collect();
        Ok(Some((self.named_rule("Form::answers::all")?, found)))
    }

    /// The narrowest words that fill whole registers with so many answers.
    fn full_answers(count: u64) -> Option<Width> { [Width::W8, Width::W16, Width::W32, Width::W64].into_iter().find(|w| (count * w.bits() as u64).is_multiple_of(128)) }

    /// What the body of `f` comes to.
    fn last_of(&mut self, f: Local, count: usize, inputs: &[Local]) -> Result<Option<Last>> {
        let mut body = self.t.shift(f, count)?;
        for i in (0..count).rev() { let x = self.t.var(i)?; body = self.t.apply(body, &[x])?; }
        let done = self.done_to_lanes()?;
        let mut named = None;
        for _ in 0..16 {
            body = self.handed_over(body)?;
            if let N::Var(i) = self.t.el.a.get(body) && (i as usize) < count {
                let name = match (count, i) { (1, _) => "Lanes::apart::same_one", (_, 1) => "Lanes::apart::first_of_two", _ => "Lanes::apart::second_of_two" };
                return Ok(Some((name, vec![], vec![])))
            }
            if let Some(c) = self.without_inputs(body, count)? {
                let name = if count == 1 { "Lanes::apart::known_of_one" } else { "Lanes::apart::known_of_two" };
                return Ok(Some((name, vec![], vec![c])))
            }
            for done in done.iter() {
                let (args, by_name) = match self.t.el.a.head_args(body) {
                    (N::Global(id, _), args) if id == done.f && args.len() == done.given + done.parts => (args, true),
                    _ => match self.applies(&done.body, &[self.t.src(body)])? {
                        Some(found) => (found.into_iter().map(|x| x.unwrap().x).collect(), false),
                        None => continue,
                    },
                };
                let whole = done.parts == count && args[done.given..].iter().enumerate().all(|(i, &x)| matches!(self.t.el.a.get(x), N::Var(j) if j as usize == count - 1 - i));
                // Each time there has to be less to do. If it is all that `f` does, and `f` has its name,
                // there is no operation for words like these.
                if whole && by_name { named = Some(done.f) }
                if whole && named == Some(done.f) { continue }
                let Some((name, mids, mut functions)) = self.split_off(done, &args, count, inputs)? else { continue };
                if !whole { return Ok(Some((name, mids, functions))) }
                functions.truncate(1);
                return Ok(Some((if count == 1 { "Lanes::apart::named_one" } else { "Lanes::apart::named_two" }, vec![], functions)))
            }
            let (head, args) = self.t.el.a.head_args(body);
            // `if c { a } else { b }`, where neither side uses what `c` says.
            if let N::Rec(id, _) = head && self.t.el.module.recursors[&id] == self.boolean && let [_, no, yes, c] = args[..] {
                let mut functions = vec![];
                for x in [c, yes, no] {
                    let mut f = x;
                    for (i, &ty) in inputs.iter().enumerate().rev() { let ty = self.t.shift(ty, i)?; f = self.t.lam(ty, f)?; }
                    functions.push(f);
                }
                return Ok(Some((if count == 1 { "Lanes::apart::chosen_one" } else { "Lanes::apart::chosen_two" }, vec![], functions)))
            }
            let next = if let N::Global(..) = head { let x = self.t.el.a.unfold(self.t.el.module, body)?; self.t.copy(x)? } else { body };
            let next = if next == body { self.t.whnf(body)? } else { next };
            if next == body { return Ok(None) }
            body = next;
        }
        Ok(None)
    }

    /// `(λ x => b)(a)` with `a` for `x`. No name is opened for it.
    fn handed_over(&mut self, mut x: Local) -> Result<Local> {
        while let (N::Lam(_, b), args) = self.t.el.a.head_args(x) && !args.is_empty() {
            let b = self.t.sub(b, args[0])?;
            x = self.t.apply(b, &args[1..])?;
        }
        Ok(x)
    }

    fn done_to_lanes(&mut self) -> Result<Rc<Vec<Done>>> {
        if let Some(done) = &self.lane_functions { return Ok(done.clone()) }
        let mut done: Vec<Done> = vec![];
        for (name, parts) in GIVEN {
            let rules = self.rules.get(&self.t.id(name)).cloned().unwrap_or_default();
            for rule in rules {
                let (N::Global(f, _), given) = self.t.el.a.head_args(rule.args[parts + 2]) else { continue };
                if done.iter().any(|d| d.f == f) { continue }
                let count = given.len() + parts;
                let mut x = self.t.global_id(f)?;
                for i in (0..count).rev() { let y = self.t.var(i)?; x = self.t.apply(x, &[y])?; }
                let x = self.t.el.a.unfold(self.t.el.module, x)?;
                let x = self.t.copy(x)?;
                done.push(Done { f, given: given.len(), parts, body: Self::pattern(f, count, x) });
            }
        }
        // A function that does one of the others last, and something before it, is found before that one.
        let names: Vec<_> = done.iter().map(|d| d.f).collect();
        done.sort_by_key(|d| !matches!(self.t.el.a.head_of(d.body.args[0]), N::Global(f, _) if names.contains(&f)));
        let done = Rc::new(done);
        self.lane_functions = Some(done.clone());
        Ok(done)
    }

    fn split_off(&mut self, done: &Done, args: &[Local], count: usize, inputs: &[Local]) -> Result<Option<Last>> {
        let mut f = self.t.global_id(done.f)?;
        let ty = self.t.el.module.db.borrow().decl_type(done.f).map_err(|_| "invalid function")?;
        let N::Global(_, ls) = self.t.el.a.get(f) else { unreachable!() };
        let ty = self.t.el.a.import(self.t.el.module, ty, ls, 0)?;
        let mut ty = self.t.copy(ty)?;
        let (mut mids, mut functions) = (vec![], vec![]);
        for (i, &x) in args.iter().enumerate() {
            ty = self.t.whnf(ty)?;
            let N::Pi(a, b) = self.t.el.a.get(ty) else { return Ok(None) };
            if i < done.given {
                let Some(x) = self.without_inputs(x, count)? else { return Ok(None) };
                f = self.t.apply(f, &[x])?;
            } else {
                let Some(a) = self.without_inputs(a, count)? else { return Ok(None) };
                mids.push(a);
                let mut part = x;
                for (i, &ty) in inputs.iter().enumerate().rev() { let ty = self.t.shift(ty, i)?; part = self.t.lam(ty, part)?; }
                functions.push(part);
            }
            ty = self.t.sub(b, x)?;
        }
        functions.insert(0, f);
        Ok(Some((match (done.parts, count) {
            (1, 1) => "Lanes::apart::one_of_one",
            (2, 1) => "Lanes::apart::two_of_one",
            (1, _) => "Lanes::apart::one_of_two",
            _ => "Lanes::apart::two_of_two",
        }, mids, functions)))
    }

    /// `x` outside of the function, if it says nothing about what the function takes.
    fn without_inputs(&mut self, x: Local, count: usize) -> Result<Option<Local>> {
        for i in 0..count { if self.t.el.a.depends_on(x, i as u32, self.t.d)? { return Ok(None) } }
        let mut x = x;
        for _ in 0..count { x = self.t.without(x)?; }
        Ok(Some(x))
    }
}
