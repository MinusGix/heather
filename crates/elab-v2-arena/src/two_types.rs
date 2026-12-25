//! `a * b` for values of two types, as a function declares it:
//!
//! ```text
//! fn Matrix::mul as *<K: Semiring>({ m, n, p: ℕ }, A: Matrix<m, n, K>, B: Matrix<n, p, K>) → Matrix<m, p, K> { … }
//! fn Matrix::scale as *<K: Semiring>({ m, n: ℕ }, c: K, A: Matrix<m, n, K>) → Matrix<m, n, K> { … }
//! ```
//!
//! A class gives `*` a meaning for two values of one type. Such a function is
//! about the types that it names, here `Matrix`, and it comes first where its
//! types fit. So a product of two square matrices is the same as any other
//! product of matrices, and theorems about all sizes are about it too.
//!
//! An import must not change what a line means. So a function that others can
//! have the types without has to be the same as what `*` is there without it.
use super::*;
use declared::Meaning;
use k1_arena::Tag;
use std::cmp::Reverse;

pub(super) const TIMES: &str = "*";

/// What a parameter is about.
#[derive(Clone, Copy, PartialEq)]
enum About { Anything, Nat, Named(u32) }

/// A function that is written with a sign, and what its two values are about.
#[derive(Clone, Copy)]
pub(super) struct Times { pub(super) id: u32, about: [About; 2] }

impl Times {
    /// How many of its values it names a type for.
    fn special(&self) -> usize { self.about.iter().filter(|a| **a != About::Anything).count() }

    /// Which value is the set, or the like, for the signs of [sets].
    pub(super) fn whole(&self) -> usize { whole(&self.about) }
}

/// The first value whose type has a name. In `Mem(x: A, xs: List<A>)` that is the second.
fn whole(about: &[About]) -> usize { about.iter().position(|a| matches!(a, About::Named(_))).unwrap_or(0) }

/// A value with its type, or an expression that the type of the parameter
/// decides about, such as a number.
#[derive(Clone, Copy)]
pub(super) enum Factor { Value(E, E), Open(Index) }

impl Module {
    /// What the values are about that a function takes.
    fn about(&self, id: u32) -> Vec<About> {
        let modes = self.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let db = self.db.borrow();
        let mut found = vec![];
        let mut ty = db.decl_type(id).ok();
        for i in 0.. {
            let Some(node) = ty.and_then(|t| db.view(t)).filter(|n| n.tag == Tag::Pi) else { break };
            ty = node.children().nth(1);
            if modes.get(i).is_some_and(|p| p.mode != Mode::Explicit) { continue }
            let mut head = node.children().next().and_then(|x| db.view(x));
            while let Some(n) = head && n.tag == Tag::App { head = n.children().next().and_then(|x| db.view(x)); }
            found.push(match head {
                Some(n) if n.tag == Tag::Const => About::Named(n.operands[0]),
                Some(n) if n.tag == Tag::Nat => About::Nat,
                _ => About::Anything,
            });
        }
        found
    }

    /// [Times::whole] of a function.
    pub(super) fn whole(&self, id: u32) -> usize { whole(&self.about(id)) }

    /// Why a function can't be written with this sign.
    pub(super) fn refuses_sign(&self, symbol: &str, id: u32) -> Option<String> {
        let about = self.about(id);
        if symbol != TIMES {
            if matches!(about[..], [About::Named(_), _]) || symbol == sets::MEMBER && matches!(about[..], [_, About::Named(_)]) { return None }
            return Some(format!("a function is written `{symbol}` for the type that {} names, and this one names none",
                if symbol == sets::MEMBER { "one of its values" } else { "its first value" }))
        }
        if about.iter().any(|a| matches!(a, About::Named(_))) { return None }
        Some("a function is written `*` for the types that its two values name, and this one names none. An instance of a class gives `*` its meaning for two values of one type".into())
    }

    pub(super) fn with_sign(&self, symbol: &str) -> Vec<Times> {
        self.notations.iter().filter(|n| n.0 == symbol && self.knows(n.1))
            .filter_map(|n| Some(Times { id: n.1, about: self.about(n.1).try_into().ok()? })).collect()
    }
}

/// `a * b`, as it is written.
struct Written { at: [Index; 2], factors: [Factor; 2] }

/// The product with its type, or two operands and the type that they have.
type Product = std::result::Result<(E, E), (E, E, E)>;

impl Elab<'_, '_> {
    /// `a * b`, by the function for the types of `a` and `b`. Without one, these
    /// are the operands of an operator that is about one type.
    pub(super) fn factors(&mut self, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<Product> {
        let mut found = self.module.with_sign(TIMES);
        let numbers = [a, b].map(|x| self.only_numbers(x));
        if found.is_empty() || numbers == [true, true] { return self.operands(a, b, expected, d).map(Err) }
        let at = usize::from(self.second_tells(a, b));
        let (first, second) = if at == 1 { (b, a) } else { (a, b) };
        let (x, t) = self.first_operand(first, expected, d)?;
        self.keep_fitting(&mut found, at, t, d)?;
        let mut other = None;
        if numbers[1 - at] { found.retain(|f| f.about[1 - at] == About::Anything); }
        else if !found.is_empty() {
            match self.tried(|el| el.infer(second, d))? {
                Ok((y, u)) => { other = Some((y, u)); self.keep_fitting(&mut found, 1 - at, u, d)?; }
                // `A * _` can only be about the type that the function names.
                Err(e) if found.iter().all(|f| f.about[at] != About::Anything) => return Err(e),
                Err(_) => found.clear(),
            }
        }
        let product = Written { at: [a, b], factors: order(at, Factor::Value(x, t), other.map_or(Factor::Open(second), |(y, u)| Factor::Value(y, u))) };
        if let Some(id) = self.function_for(found, &product, d)? && !self.means_without(id, &product, at, d)? {
            return self.multiplied(id, product.factors, product.at, None, d).map(Ok)
        }
        let y = self.other_operand(first, t, second, other, d)?;
        Ok(Err(if at == 1 { (y, x, t) } else { (x, y, t) }))
    }

    /// Keep the functions whose parameter `at` can be about `ty`.
    pub(super) fn keep_fitting(&mut self, found: &mut Vec<Times>, at: usize, ty: E, d: usize) -> Result<()> {
        self.keep_fitting_at(found, |_| at, ty, d)
    }

    pub(super) fn keep_fitting_at(&mut self, found: &mut Vec<Times>, at: impl Fn(&Times) -> usize, ty: E, d: usize) -> Result<()> {
        let names: Vec<_> = found.iter().filter_map(|f| match f.about[at(f)] { About::Named(id) => Some(id), _ => None }).collect();
        let nat = self.is_nat(ty, d)?;
        let head = if nat || names.is_empty() { None } else {
            let ty = self.a.expose(self.module, ty, &|id| names.contains(&id), d)?;
            match self.a.head_of(ty) { Global(id, _) => Some(id), _ => None }
        };
        found.retain(|f| match f.about[at(f)] { About::Anything => true, About::Nat => nat, About::Named(id) => head == Some(id) });
        Ok(())
    }

    /// Which of these functions to take. The own ones come first, and then the
    /// most special. Others that fit have to be the same, and then it is the
    /// oldest, unless whoever has the more special one has the other too.
    fn function_for(&mut self, mut found: Vec<Times>, product: &Written, d: usize) -> Result<Option<u32>> {
        if found.len() < 2 { return Ok(found.first().map(|f| f.id)) }
        let module: &Module = self.module;
        found.sort_by_cached_key(|f| (!module.names.own(f.id), Reverse(f.special()), module.age_of(&[f.id])));
        let about = self.about_both(product)?;
        let brings = |x: u32, y: u32| module.bring(&[&about[..], &[x]].concat(), &[y]);
        let mut best: Option<&Times> = None;
        for f in &found {
            let Some(old) = best else {
                if self.asked(|el| el.multiplied(f.id, product.factors, product.at, None, d).map(drop))?.is_some() { best = Some(f); }
                continue
            };
            if module.names.own(old.id) && !module.names.own(f.id) { break }
            if f.special() < old.special() && brings(old.id, f.id) && brings(f.id, old.id) { continue }
            let same = self.asked(|el| {
                el.pending.clear();
                let x = el.multiplied(old.id, product.factors, product.at, None, d)?.0;
                let y = el.multiplied(f.id, product.factors, product.at, None, d)?.0;
                el.resolve_known()?;
                let (x, y) = (el.a.zonk(x)?, el.a.zonk(y)?);
                Ok(el.a.equal_within(el.module, x, y))
            })?;
            match same {
                None => {}
                Some(true) => if module.age_of(&[f.id]) < module.age_of(&[old.id]) { best = Some(f); },
                Some(false) => {
                    let [f, g] = [old.id, f.id].map(|id| self.instance_name(id));
                    return Err(instance::two_meanings(format!("`*` has two meanings here, {f} and {g}, and they aren't equal by computing")))
                }
            }
        }
        // If none fits, the most special one says why.
        Ok(best.or_else(|| found.iter().min_by_key(|f| Reverse(f.special()))).map(|f| f.id))
    }

    /// Whether to take what the product means without this function, by a class
    /// or on ℕ. That is only a question if the types don't bring the function.
    fn means_without(&mut self, id: u32, product: &Written, at: usize, d: usize) -> Result<bool> {
        let about = self.about_both(product)?;
        if self.module.names.own(id) || self.module.bring(&about, &[id]) { return Ok(false) }
        let Factor::Value(x, t) = product.factors[at] else { return Ok(false) };
        let other = match product.factors[1 - at] { Factor::Value(y, u) => Some((y, u)), Factor::Open(_) => None };
        let without = self.asked(|el| {
            el.pending.clear();
            let y = el.other_operand(product.at[at], t, product.at[1 - at], other, d)?;
            let given = order(at, x, y);
            let mut usual = match if t == E::NAT { None } else { el.meaning_of(TIMES, t, d)? } {
                Some(mut m) => { m.apply(el, &given)?; m }
                None => Meaning::from(el.operate(TIMES, t, given, product.at[1], d)?, vec![]),
            };
            let Ok((mut f, ty)) = el.tried(|el| { let found = el.multiplied(id, product.factors, product.at, None, d)?; el.resolve_known()?; Ok(found) })? else { return Ok(true) };
            (usual.f, f) = (el.a.zonk(usual.f)?, el.a.zonk(f)?);
            // The instances that it needs are from somewhere too.
            let needs = el.a.mentioned(f)?.into_iter().filter(|i| *i != id && !about.contains(i));
            let own = Meaning::from((f, ty), [id].into_iter().chain(needs).collect());
            Ok(el.own_or_made(TIMES, t, Some(own), usual)?.by.first() != Some(&id))
        })?;
        Ok(without == Some(true))
    }

    /// What both values and their types mention. Whoever writes this product has it.
    fn about_both(&mut self, product: &Written) -> Result<Vec<u32>> {
        let mut found = vec![];
        for f in product.factors { if let Factor::Value(x, t) = f { found.extend(self.a.mentioned(x)?); found.extend(self.a.mentioned(t)?); } }
        Ok(found)
    }

    /// The answer to a question, if it has one, without a trace of asking.
    fn asked<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<Option<T>> {
        let mut answer = None;
        let _: Result<()> = self.tried(|el| { answer = Some(f(el)?); Err("only a question".into()) })?;
        Ok(answer)
    }

    /// The function at two values. What they are says what its other arguments
    /// are, or what is expected does.
    pub(super) fn multiplied(&mut self, id: u32, factors: [Factor; 2], at: [Index; 2], expected: Option<E>, d: usize) -> Result<(E, E)> {
        let mut open = vec![];
        let (f, ty) = self.applied_to(id, factors, at, |el, i, dom| {
            let hole = el.a.fresh(el.ctx, dom)?;
            open.push((i, hole, dom));
            Ok(hole)
        }, d)?;
        if let Some(t) = expected { self.a.attempt(self.module, t, ty, true).map_err(|e| self.mismatch(e, t, ty))?; }
        for (i, hole, dom) in open {
            let dom = self.a.zonk(dom)?;
            let x = self.check(i, dom, d)?;
            self.a.attempt(self.module, hole, x, true)?;
        }
        Ok((self.a.zonk(f)?, self.a.zonk(ty)?))
    }

    /// The function at two values, where `open` says what stands for an expression
    /// of a type for now.
    pub(super) fn applied_to(&mut self, id: u32, factors: [Factor; 2], at: [Index; 2], mut open: impl FnMut(&mut Self, Index, E) -> Result<E>, d: usize) -> Result<(E, E)> {
        // Without hidden parameters, nothing is recorded.
        let modes = self.module.modes.get(&id).map_or(vec![Mode::Explicit; 2], |ps| ps.iter().map(|p| p.mode).collect());
        let (mut f, mut ty) = self.global(id, None)?;
        let mut factors = factors.into_iter().zip(at);
        for mode in modes {
            let pi = self.a.whnf(self.module, ty, d)?;
            let Pi(dom, rest) = self.a.get(pi) else { return Err("a function with two values".into()) };
            let x = match mode {
                Mode::Implicit => self.implicit(dom)?,
                Mode::Inst => self.defer(dom)?,
                _ => match factors.next().ok_or("a function with two values")? {
                    (Factor::Value(x, u), i) => {
                        self.a.attempt(self.module, dom, u, true).map_err(|e| self.mismatch(e, dom, u).at(self.ast[i].span))?;
                        x
                    }
                    (Factor::Open(i), _) => open(self, i, dom)?,
                }
            };
            f = self.a.put(App(f, x))?;
            ty = self.a.sub(rest, x)?;
        }
        Ok((f, ty))
    }
}

fn order<T>(at: usize, x: T, y: T) -> [T; 2] { if at == 1 { [y, x] } else { [x, y] } }
