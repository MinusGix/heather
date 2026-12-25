//! An arm that stands in several places of a match. The elaborator writes a `_` arm wherever it
//! is meant: `match args { [word, name] => a, _ => n }` asks three questions, and three answers
//! lead to `n`. The code has `n` once, behind a label.
//!
//! For that, the match is read with `Some(a)` and `None` in the place of `a` and of each `n`.
//! `Some(a)` goes where the whole match goes, and `None` jumps to the label:
//!
//! ```text
//! match args { [word, name] => a, _ => n }
//!     == or_shared(match args { [word, name] => Some(a), _ => None }, n)
//! ```
//!
//! Both sides are the same match with other arms, so the proof is this match again, and each arm
//! of it is `Refl()`.
use super::*;

/// A match on a value of type `from`, applied to `extra`. `head` is the match without either.
struct Tree { head: Local, from: Local, family: u32, arms: Vec<Local>, on: Local, extra: Vec<Local>, motive: Local }

/// The two types that a match gets: with `Some` or `None` as its result, and the equation.
struct Types { of: Local, some: Local, none: Local, option: Local, or: Local, arm: Local }

impl Reader<'_, '_, '_> {
    /// `match x { p => a, _ => n }` with one `n`, if it stands in several places.
    pub(super) fn shared(&mut self, whole: Local, ty: Local, line: &mut Line, dest: &Dest) -> Result<Option<Read>> {
        if self.tree(whole)?.is_none() { return Ok(None) }
        let Some(arm) = self.repeated(whole)? else { return Ok(None) };
        let of = ty;
        let option = { let f = self.t.known("Option")?; let f = self.t.global_id(f)?; self.t.apply(f, &[of])? };
        let ctor = |me: &mut Self, name| -> Result<Local> { let f = me.t.known(name)?; let f = me.t.global_id(f)?; me.t.apply(f, &[of]) };
        let (some, none) = (ctor(self, "Some")?, ctor(self, "None")?);
        let or = self.t.call("or_shared", &[of])?;
        let types = Types { of, some, none, option, or, arm };
        let Some((after, is)) = self.with_one(whole, 0, &types)? else { return Ok(None) };

        let before = self.before(line);
        let env = self.t.at(line.scope.env)?;
        let small = self.t.call("Small", &[line.scope.ts, env])?;
        self.t.ctx.push(small);
        let right = self.t.apply(or, &[after, arm])?;
        let equation = [self.t.shift(of, 1)?, self.t.shift(whole, 1)?, self.t.shift(right, 1)?, self.t.shift(is, 1)?];
        let (after, option, arm1) = (self.t.shift(after, 1)?, self.t.shift(option, 1)?, self.t.shift(arm, 1)?);
        let rest = self.read_shared(after, option, arm1, equation[0], line, dest);
        let e = match rest { Ok(rest) => return self.by_equation(equation, rest, &line.scope, dest).map(Some), Err(e) => e };
        // Where an arm stands, a test that came before can be needed for it. Then it is read there.
        if !self.t.el.module.cant_read(&e) { return Err(e) }
        self.take_back(before, line);
        self.apart.insert(arm);
        self.shared(whole, ty, line, dest)
    }

    /// A match that is read arm by arm, or as tests of how long a list is.
    pub(super) fn whole_match(&mut self, view: &View) -> Result<Option<Local>> {
        match view {
            View::Run(_, Run::Cases(_)) => self.view_term(view).map(Some),
            View::Run(_, Run::Same(rule, found)) if rule.id == self.t.id("Form::match_first") || rule.id == self.t.id("Form::match_from") => {
                // The match as a function of the list, and the list.
                let (f, xs) = (self.t.term(found[2].as_ref().unwrap())?, self.t.term(found[3].as_ref().unwrap())?);
                let N::Lam(_, body) = self.t.el.a.get(f) else { return Ok(None) };
                let on = match found.get(4) {
                    None => xs,
                    Some(k) => {
                        let (item, k) = (self.t.term(found[0].as_ref().unwrap())?, self.t.term(k.as_ref().unwrap())?);
                        let drop = self.t.known("List::drop")?;
                        let drop = self.t.global_id(drop)?;
                        self.t.apply(drop, &[item, xs, k])?
                    }
                };
                self.t.sub(body, on).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// Code for `or_shared(x, n)`: first `x`, which leaves with `None` to a label, and there `n`.
    fn read_shared(&mut self, x: Local, option: Local, n: Local, ty: Local, line: &mut Line, dest: &Dest) -> Result<Read> {
        let mut outs = vec![vec![]];
        outs.extend(dest.outs.iter().cloned());
        self.t.ctx.push(option);
        let (ty1, ways, v) = (self.t.shift(ty, 1)?, dest.ways, self.t.var(0)?);
        let out = self.t.at(dest.out)?;
        let out = self.t.call("shared", &[ty1, ways, out, v])?;
        let out = self.t.leave(out)?;
        let gone = Rc::default();
        let to = To::Or { other: 0, gone: Rc::clone(&gone), done: Rc::new(self.inner(dest, &[vec![]])?) };
        let mut to = self.dest_of(outs, to, out)?;
        to.last = self.last_shared(option, &line.scope, dest)?;
        let e = self.t.exp(x);
        let first = self.tail(e, option, line.scope.clone(), &to)?;
        let mark = self.log.len();
        for &at in gone.borrow().iter() { if at < line.scope.size { self.is_gone(at); } }
        let e = self.t.exp(n);
        let then = self.tail(e, ty, line.scope.clone(), dest)?;
        self.forget(mark);
        let (x, n) = (self.t.at(first.value)?, self.t.at(then.value)?);
        let (p, ts, env, out) = (self.program()?, line.scope.ts, self.t.at(line.scope.env)?, self.t.at(dest.out)?);
        let (h, g, none) = (self.t.at(first.proof)?, self.t.at(then.proof)?, self.t.tys(&[])?);
        let code = self.t.call("Code::block", &[dest.ways, ts, none, first.code, then.code])?;
        let value = self.t.call("or_shared", &[ty, x, n])?;
        let of = [ty, p, dest.ways, ts, first.code, then.code, env, out, x, n];
        let stops = first.stops || then.stops;
        let proof = if stops {
            let claim = self.claim(dest, value)?;
            // The claim for any result: that of the arm is about `n`, and that of the whole about `or_shared(x, n)`.
            self.t.ctx.push(ty);
            let z = self.t.var(0)?;
            let each = self.claim(dest, z)?;
            let each = self.t.leave(each)?;
            let left = self.t.at(first.left)?;
            let (q, up) = if first.stops { (self.claim(&to, x)?, self.adds_or_shared(&to, dest, x, option, ty, n)?) } else { (claim, self.same_claim(claim)?) };
            let h = self.or(first.stops, [p, to.ways, ts, first.code, env, left], q, h)?;
            let g = if then.stops { g } else { self.arm_or(&then, dest, &line.scope)? };
            self.t.call("or_with_shared", &[&of[..], &[q, each, h, g, up]].concat())?
        } else { self.t.call("read_shared", &[&of[..], &[h, g]].concat())? };
        self.done_or(stops, code, proof, value, dest)
    }

    /// `x` as a match whose arms are written out.
    fn tree(&mut self, x: Local) -> Result<Option<Tree>> {
        let (N::Rec(id, _), args) = self.t.el.a.head_args(x) else { return Ok(None) };
        let Some(&family) = self.t.el.module.recursors.get(&id) else { return Ok(None) };
        let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
        let shape = &self.t.el.module.families[&family];
        let count = shape.constructor_count();
        let on = params + 1 + count;
        if !shape.is_plain() || args.len() <= on { return Ok(None) }
        // This one is decided while the code is read.
        if let N::Global(c, _) = self.t.el.a.head_of(args[on]) && self.t.el.module.built_by(c).is_some() { return Ok(None) }
        let inputs: Vec<_> = (0..count).map(|k| shape.inputs_of(k)).collect();
        let (arms, extra) = (args[params + 1..on].to_vec(), args[on + 1..].to_vec());
        for (&arm, inputs) in arms.iter().zip(inputs) { if self.inside(arm, inputs + extra.len()).is_none() { return Ok(None) } }
        // The type of the result, after what the match is applied to.
        let Some(mut motive) = self.inside(args[params], 1) else { return Ok(None) };
        let N::Lam(from, _) = self.t.el.a.get(args[params]) else { unreachable!() };
        for _ in &extra { let N::Pi(_, b) = self.t.el.a.get(motive) else { return Ok(None) }; motive = b; }
        let mut head = x;
        for _ in on..args.len() { let N::App(f, _) = self.t.el.a.get(head) else { unreachable!() }; head = f; }
        Ok(Some(Tree { head, from, family, arms, on: args[on], extra, motive: args[params] }))
    }

    /// The body of each arm, below what it gets. What the match gives for the rest of a list is written out
    /// there, since the elaborator hands it on to the next match, and here it has another type.
    fn bodies(&mut self, tree: &Tree) -> Result<Vec<Local>> {
        let shape = &self.t.el.module.families[&tree.family];
        let mut out = vec![];
        for (k, &arm) in tree.arms.iter().enumerate() {
            let (children, inputs) = (shape.children_of(k), shape.inputs_of(k));
            let fields = inputs - children.len();
            let mut body = self.inside(arm, fields).unwrap();
            for (j, &(field, _)) in children.iter().enumerate() {
                let N::Lam(_, inner) = self.t.el.a.get(body) else { unreachable!() };
                // As a call, so that this isn't taken for a match that stands here: that would never end.
                let (head, var) = (self.t.shift(tree.head, fields + j + 1)?, self.t.var(0)?);
                let (whole, ty) = (self.t.apply(head, &[var])?, self.t.shift(tree.from, fields + j)?);
                let (call, rest) = (self.t.lam(ty, whole)?, self.t.var(fields + j - 1 - field)?);
                let rest = self.t.apply(call, &[rest])?;
                let inner = self.t.sub(inner, rest)?;
                body = self.t.shift(inner, 1)?;
            }
            out.push(self.inside(body, tree.extra.len()).unwrap());
        }
        Ok(out)
    }

    /// The body of a function that takes that many things.
    fn inside(&self, mut f: Local, count: usize) -> Option<Local> {
        for _ in 0..count { let N::Lam(_, b) = self.t.el.a.get(f) else { return None }; f = b; }
        Some(f)
    }

    /// The first arm of a match, or of the matches in its arms, that stands there more than once.
    fn repeated(&mut self, whole: Local) -> Result<Option<Local>> {
        let mut all = vec![];
        self.places_of_arms(whole, 0, &mut all)?;
        // Equal arms begin alike, and most arms don't. So few are looked through.
        let mut alike: HashMap<_, usize> = HashMap::default();
        for x in &all[1..] { *alike.entry(x.2).or_default() += 1; }
        let mut found: Vec<(Local, usize)> = vec![];
        for &(x, under, begins) in &all[1..] {
            if alike[&begins] == 1 || self.uses_inner(x, under)? { continue }
            let x = self.t.lower(x, under as u32, 0)?;
            match found.iter_mut().find(|a| a.0 == x) { Some(old) => old.1 += 1, None => found.push((x, 1)) }
        }
        for (x, times) in found { if times > 1 && !self.apart.contains(&x) && !self.is_handed_over(x)? { return Ok(Some(x)) } }
        Ok(None)
    }

    /// Whether `x` uses one of the `count` innermost variables.
    fn uses_inner(&mut self, x: Local, count: usize) -> Result<bool> {
        let mut seen = HashSet::default();
        let mut todo = vec![(x, 0)];
        while let Some((x, under)) = todo.pop() {
            if self.t.el.a.loose(x) as usize <= under || !seen.insert((x, under)) { continue }
            self.t.el.a.tick(0)?;
            let node = self.t.el.a.get(x);
            if let N::Var(i) = node && (under..under + count).contains(&(i as usize)) { return Ok(true) }
            node.map(|y, binds| { todo.push((y, under + binds as usize)); Ok(y) })?;
        }
        Ok(false)
    }

    /// The arms of a match and of the matches in these arms, each with how deep it stands and how it begins. One comes
    /// before the arms inside of it.
    fn places_of_arms(&mut self, x: Local, under: usize, all: &mut Vec<(Local, usize, (N, usize))>) -> Result<()> {
        self.t.el.a.tick(under)?;
        let (head, args) = self.t.el.a.head_args(x);
        let head = match head { N::Var(i) if i as usize >= under => N::Var(i - under as u32), N::Var(_) => N::Var(u32::MAX), head => head };
        all.push((x, under, (head, args.len())));
        let Some(tree) = self.tree(x)? else { return Ok(()) };
        for (k, body) in self.bodies(&tree)?.into_iter().enumerate() {
            let inputs = self.t.el.module.families[&tree.family].inputs_of(k) + tree.extra.len();
            self.places_of_arms(body, under + inputs, all)?;
        }
        Ok(())
    }

    /// Whether there is no code for `x`, since it is a constant or in a register, or made of such values.
    fn is_handed_over(&mut self, x: Local) -> Result<bool> {
        let (head, args) = self.t.el.a.head_args(x);
        Ok(match head {
            N::Var(_) => args.is_empty(),
            N::Global(id, _) if let Some(family) = self.t.el.module.built_by(id) => {
                let params = self.t.el.module.modes.get(&family).map_or(0, Vec::len);
                for &a in args.iter().skip(params) { if !self.is_handed_over(a)? { return Ok(false) } }
                true
            }
            N::Fst(y) | N::Snd(y) => args.is_empty() && self.is_handed_over(y)?,
            _ => self.t.el.a.is_closed(x),
        })
    }

    /// `x` with `None` for the arm and `Some(…)` for the others, and that it is the same with the arm put back.
    fn with_one(&mut self, x: Local, under: usize, types: &Types) -> Result<Option<(Local, Local)>> {
        let of = self.t.shift(types.of, under)?;
        let arm = self.t.shift(types.arm, under)?;
        if x == arm { return Ok(Some((self.t.shift(types.none, under)?, self.t.refl(of, x)?))) }
        let Some(tree) = self.tree(x)? else { return Ok(None) };
        let shape = &self.t.el.module.families[&tree.family];
        let extra = tree.extra.len();
        let mut all = vec![];
        let mut some = false;
        for (k, body) in self.bodies(&tree)?.into_iter().enumerate() {
            let inputs = shape.inputs_of(k) + extra;
            let there = self.with_one(body, under + inputs, types)?;
            some |= there.is_some();
            all.push((body, there));
        }
        if !some { return Ok(None) }
        let option = self.motive(&tree, under, types.option)?;
        let mut arms = vec![];
        for (k, (body, there)) in all.iter().enumerate() {
            let inputs = shape.inputs_of(k) + extra;
            let made = match there {
                Some((made, _)) => *made,
                None => { let some = self.t.shift(types.some, under + inputs)?; self.t.apply(some, &[*body])? }
            };
            arms.push(made);
        }
        // What no arm uses isn't handed to the match, or it would be a use.
        let mut keep = vec![];
        for i in 0..extra {
            let mut used = self.takes(option, 1 + i)?;
            for (k, &made) in arms.iter().enumerate() {
                let arm = self.around(&tree, k, option, made)?;
                used = used || self.takes(arm, shape.inputs_of(k) + i)?;
            }
            keep.push(used);
        }
        let option = self.taking(option, 1, &keep)?;
        let mut head = self.recursor_of(tree.from, option)?;
        for (k, made) in arms.into_iter().enumerate() {
            let arm = self.around(&tree, k, option, made)?;
            let arm = self.taking(arm, shape.inputs_of(k), &keep)?;
            head = self.t.apply(head, &[arm])?;
        }
        // `match y { … } == or_shared(match y { … }, n)` for any `y`.
        let by = 1 + extra;
        let (left, right) = (self.t.shift(tree.head, by)?, self.t.shift(head, by)?);
        let given: Vec<_> = (0..by).rev().map(|i| self.t.var(i)).collect::<Result<_>>()?;
        let kept = |given: &[Local]| -> Vec<Local> { given.iter().zip([true].iter().chain(&keep)).filter(|x| *x.1).map(|x| *x.0).collect() };
        let (left, right) = (self.t.apply(left, &given)?, self.t.apply(right, &kept(&given))?);
        let (or, n, of1) = (self.t.shift(types.or, under + by)?, self.t.shift(types.arm, under + by)?, self.t.shift(types.of, under + by)?);
        let right = self.t.apply(or, &[right, n])?;
        let claim = self.t.put(N::Id(of1, left, right))?;
        let claim = self.motive_with(&tree, claim)?;
        let is = self.recursor_of(tree.from, claim)?;
        let mut same = vec![];
        for (k, (body, there)) in all.iter().enumerate() {
            let inputs = shape.inputs_of(k) + extra;
            let is = match there { Some((_, is)) => *is, None => { let of = self.t.shift(types.of, under + inputs)?; self.t.refl(of, *body)? } };
            same.push(self.around(&tree, k, claim, is)?);
        }
        let is = self.t.apply(is, &same)?;
        let given: Vec<_> = [tree.on].into_iter().chain(tree.extra.iter().copied()).collect();
        Ok(Some((self.t.apply(head, &kept(&given))?, self.t.apply(is, &given)?)))
    }

    /// Whether a function, or the type of one, uses what it takes after `before` other things.
    pub(super) fn takes(&mut self, mut f: Local, before: usize) -> Result<bool> {
        for i in 0..=before {
            let (N::Lam(_, b) | N::Pi(_, b)) = self.t.el.a.get(f) else { unreachable!() };
            if i == before { return self.uses_inner(b, 1) }
            f = b;
        }
        unreachable!()
    }

    /// The function without the parameters that aren't kept. The first `before` ones all are.
    fn taking(&mut self, f: Local, before: usize, keep: &[bool]) -> Result<Local> {
        if before == 0 && keep.is_empty() { return Ok(f) }
        let node = self.t.el.a.get(f);
        let (N::Lam(ty, b) | N::Pi(ty, b)) = node else { unreachable!() };
        if before == 0 && !keep[0] { let b = self.t.lower(b, 1, 0)?; return self.taking(b, 0, &keep[1..]) }
        let b = if before == 0 { self.taking(b, 0, &keep[1..])? } else { self.taking(b, before - 1, keep)? };
        self.t.put(if matches!(node, N::Lam(..)) { N::Lam(ty, b) } else { N::Pi(ty, b) })
    }

    /// The motive of the match with another type for its result, one that belongs outside of the whole match.
    fn motive(&mut self, tree: &Tree, under: usize, result: Local) -> Result<Local> {
        let result = self.t.shift(result, under + 1 + tree.extra.len())?;
        self.motive_with(tree, result)
    }

    fn motive_with(&mut self, tree: &Tree, mut result: Local) -> Result<Local> {
        let N::Lam(from, mut body) = self.t.el.a.get(tree.motive) else { unreachable!() };
        let mut types = vec![];
        for _ in &tree.extra { let N::Pi(ty, b) = self.t.el.a.get(body) else { unreachable!() }; types.push(ty); body = b; }
        for ty in types.into_iter().rev() { result = self.t.put(N::Pi(ty, result))?; }
        self.t.lam(from, result)
    }

    /// Arm `k` with another body. What it gets for the rest of a list has another type, since that is a result as well.
    fn around(&mut self, tree: &Tree, k: usize, motive: Local, body: Local) -> Result<Local> {
        let shape = &self.t.el.module.families[&tree.family];
        let (children, inputs) = (shape.children_of(k), shape.inputs_of(k));
        let fields = inputs - children.len();
        let mut types = vec![];
        let mut f = tree.arms[k];
        for i in 0..inputs + tree.extra.len() {
            let N::Lam(mut ty, b) = self.t.el.a.get(f) else { unreachable!() };
            if (fields..inputs).contains(&i) {
                let (field, _) = children[i - fields];
                let (motive, x) = (self.t.shift(motive, i)?, self.t.var(i - 1 - field)?);
                let N::Lam(_, body) = self.t.el.a.get(motive) else { unreachable!() };
                ty = self.t.sub(body, x)?;
            }
            types.push(ty);
            f = b;
        }
        let mut out = body;
        for ty in types.into_iter().rev() { out = self.t.lam(ty, out)?; }
        Ok(out)
    }
}
