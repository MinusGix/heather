//! What gets smaller in a recursion, and in which order.
//!
//! For a number that is `<`, and the proof that nothing gets smaller forever
//! comes with this crate. For any other type, an instance of the library's
//! `Descent` has the order and the proof:
//!
//! ```heather
//! fn ack(m, n: Nat) → Nat decreases (m, n) { … }
//! ```
//!
//! The parts of a pair are compared from left to right, which is the library's
//! `Lex`. The goal for the call `ack(k, x)` is `Lex(<, <, (k, x), (m, n))`, and
//! [Elab::goes_down] proves `k < m`, or `k = m` and `x < n`.
use super::*;
use super::super::{instance, strip_groups, tactics};

/// What a pair has to do that doesn't get smaller.
const LEFT_TO_RIGHT: &str = ". The first part of a pair has to get smaller, or stay the same while the second one gets smaller";

const A_TYPE: &str = "is a type";

/// Where the library has its orders.
const HOME: &str = "std::core::relation::descent";

/// An order in which every way down ends, in terms of the kernel. It has no
/// variables, so it is the same for all calls.
#[derive(Clone)]
pub(super) struct Order {
    /// The type of the values.
    pub of: KE,
    /// `less(x, y)` says that `x` is smaller.
    pub less: KE,
    /// `ends(x)` proves that every way down from `x` ends.
    pub ends: KE,
    /// The type of such proofs, and its universes. Its constructor and its
    /// recursor come right after it.
    acc: u32,
    levels: Vec<KL>,
}

impl Order {
    pub fn on_numbers(Means { laws, sup }: &Means) -> Self {
        Self { of: Nat.expr(), less: kc(laws.lt), ends: kc(sup.nat_lt_wf), acc: sup.acc, levels: vec![] }
    }

    pub fn less(&self, x: KE, y: KE) -> KE { self.less.apps([x, y]) }

    pub fn ends(&self, x: KE) -> KE { self.ends.app(x) }

    fn about(&self, id: u32, more: Option<KL>) -> KE {
        let levels = self.levels.iter().cloned().chain(more).collect();
        Const(id, levels).expr().apps([self.of.clone(), self.less.clone()])
    }

    /// The type of the proofs that every way down from `x` ends.
    pub fn acc(&self, x: KE) -> KE { self.about(self.acc, None).app(x) }

    pub fn intro(&self, x: KE, below: KE) -> KE { self.about(self.acc + 1, None).apps([x, below]) }

    /// The recursion over such a proof, which still takes `x` and the proof.
    pub fn rec(&self, level: KL, motive: KE, step: KE) -> KE { self.about(self.acc + 2, Some(level)).apps([motive, step]) }

    /// Whether this is the type `less(x, y)` for some values.
    pub fn is_less(&self, ty: &KE) -> bool {
        let App(f, _) = &**ty else { return false };
        matches!(&**f, App(less, _) if *less == self.less)
    }
}

/// An order from the library, while a function is elaborated.
#[derive(Clone, Copy)]
pub(in crate) struct By {
    pub of: E,
    pub less: E,
    ends: E,
    /// The type of `ends(x)` for a variable `x`.
    holds: E,
}

impl By {
    pub(super) fn order(&self, mut export: impl FnMut(E) -> Result<KE>) -> Result<Order> {
        let holds = export(self.holds)?;
        let (head, args) = holds.spine();
        let (Const(acc, levels), [of, less, _]) = (&**head, &args[..]) else { return Err("expected an order".into()) };
        Ok(Order { of: (*of).clone(), less: (*less).clone(), ends: export(self.ends)?, acc: *acc, levels: levels.clone() })
    }
}

/// What gets smaller, and the order if it is no number.
pub(in crate) type Falling = (E, Option<By>);

impl Module {
    /// Whether the library's orders are there.
    pub(in crate) fn compares_pairs(&self) -> bool { self.library(HOME, "Descent").is_some() }

    /// Whether this is the recursor of a type whose proofs say that every way
    /// down ends. A function with a measure recurs over such a proof.
    pub(in crate) fn recurses_along_proof(&self, id: u32) -> bool {
        self.tactics.as_ref().and_then(|s| s.decreases).is_some_and(|d| d.rec == id)
            || id >= 2 && self.library(HOME, "Acc") == Some(id - 2)
    }
}

impl Elab<'_, '_> {
    /// A written measure. The error says why it is no number, if it could have been one.
    pub(super) fn falling(&mut self, i: Index, d: usize) -> Result<Falling> {
        let several = matches!(self.ast[strip_groups(self.ast, i)].kind, s::Expr::Tuple(_));
        let number = if several { None } else {
            match self.measure(i, d) { Ok(x) => return Ok((x, None)), Err(e) => Some(e) }
        };
        if several && !self.module.compares_pairs() {
            return Err(tactics::err("a pair of numbers is compared from left to right with an order of the library. Add `import std::core;`"))
        }
        let (x, ty) = self.in_an_order(i, d).map_err(|e| number.filter(|_| !e.is_resource_error() && !e.message.contains(A_TYPE)).unwrap_or(e))?;
        if !self.module.compares_pairs() {
            let ty = self.format_local(ty, self.ctx.len());
            return Err(tactics::err(format!("its type is `{ty}`, and only numbers have an order here. The library has orders for other types. Add `import std::core;`")))
        }
        Ok((x, Some(self.order_on(ty)?)))
    }

    /// The value and its type. In a pair, a part that has a size counts as a number.
    fn in_an_order(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let i = strip_groups(self.ast, i);
        let s::Expr::Tuple(parts) = &self.ast[i].kind else {
            let (x, ty) = self.infer(i, d)?;
            let sort = self.a.whnf(self.module, ty, d)?;
            if !matches!(self.a.get(sort), S::Sort(_)) { return Ok((x, ty)) }
            let shown = self.format_local(x, self.ctx.len());
            return Err(tactics::err(format!("`{shown}` {A_TYPE}, and a value has to get smaller. Write the one that does at each call, as in `decreases n`")).at(self.ast[i].span))
        };
        let mut found = vec![];
        for part in parts.iter().copied() {
            let number = self.tried(|el| el.measure(part, d))?;
            found.push(match number { Ok(x) => (x, E::NAT), Err(_) => self.in_an_order(part, d)? });
        }
        let mut all = found.pop().ok_or("expected something that gets smaller")?;
        while let Some(x) = found.pop() { all = self.paired(x, all)?; }
        Ok(all)
    }

    fn order_on(&mut self, ty: E) -> Result<By> {
        let level = self.carrier_level(ty, 0)?;
        let sort = self.a.put(S::Sort(level))?;
        let class = self.library_call(HOME, "Descent", &[(ty, sort)], true)?.0;
        let instance = self.algebra_instance(class).map_err(|mut e| {
            if e.message == instance::NONE {
                let ty = self.format_local(ty, self.ctx.len());
                e.message = format!("nothing says which values of `{ty}` are smaller. An instance of `Descent` from `{HOME}` can, and numbers and pairs of them have one");
            }
            e
        })?;
        let (ends, all) = self.project(instance, class, "ends")?;
        let all = self.a.whnf(self.module, all, 0)?;
        let S::Pi(of, holds) = self.a.get(all) else { return Err("expected an order".into()) };
        let holds = self.a.whnf(self.module, holds, 0)?;
        let &[_, less, _] = &self.a.head_args(holds).1[..] else { return Err("expected an order".into()) };
        let lowest = self.a.levels.put(KL::zero())?;
        self.a.levels.unify(level, lowest).map_err(|_| "the values that get smaller have to be in the lowest universe")?;
        self.closed_order(By { of, less, ends, holds })
    }

    /// The order with what is known by now. It can't mention the parameters.
    pub(super) fn closed_order(&mut self, by: By) -> Result<By> {
        let By { of, less, ends, holds } = by;
        let mut zonk = |x| self.a.zonk(x);
        let by = By { of: zonk(of)?, less: zonk(less)?, ends: zonk(ends)?, holds: zonk(holds)? };
        ensure([by.of, by.less, by.ends].iter().all(|&x| self.a.is_closed(x)), "the order of what gets smaller can't depend on the parameters")?;
        Ok(by)
    }

    /// Prove that something gets smaller.
    pub(super) fn goes_down(&mut self, goal: E, by: Option<By>, d: usize) -> Result<E> {
        if by.is_none() { self.decrease(goal, d) } else { self.is_below(goal, d) }
    }

    /// Prove that a value is smaller than another in an order of the library.
    fn is_below(&mut self, goal: E, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let goal = self.a.zonk(goal)?;
        let goal = self.opened(goal, d)?;
        let goal = self.a.fields_shown(self.module, goal)?;
        match self.a.head_of(goal) {
            S::Global(id, ls) if self.module.library(HOME, "Lex") == Some(id) => return self.left_to_right((id, ls), goal, d),
            S::Global(id, _) if self.module.operations().is_some_and(|ops| ops[3] == id) => return self.decrease(goal, d),
            S::Unit(level) => return self.a.put(S::Triv(level)),
            _ => {}
        }
        // Something in scope can say so.
        for i in (0..self.ctx.len()).rev() {
            let (x, ty) = self.at_position(i)?;
            let ty = self.a.zonk(ty)?;
            if self.a.unsolved(ty)? > 0 { continue }
            let ty = self.opened(ty, d)?;
            let alike = match (self.a.head_of(ty), self.a.head_of(goal)) { (S::Global(a, _), S::Global(b, _)) => a == b, (a, b) => a == b };
            if !alike { continue }
            if self.a.attempt(self.module, ty, goal, false).is_ok() { return Ok(x) }
        }
        // Or the order says something simpler here.
        if let Some(next) = self.a.next_form(self.module, goal, d)?
            && let Ok(proof) = self.undoing(|r| r.is_err(), |el| el.is_below(next, d + 1))?
        {
            return Ok(proof)
        }
        match self.undoing(|r| r.is_err(), |el| el.decrease(goal, d))? {
            Err(e) if e.message.starts_with("omega: unsupported goal") => {
                let goal = self.format_local(goal, self.ctx.len());
                Err(tactics::err(format!("a proof of `{goal}` has to be in scope, as from `have`")))
            }
            result => result,
        }
    }

    /// The first parts get smaller, or they are equal and the second ones do.
    fn left_to_right(&mut self, (id, ls): (u32, u32), goal: E, d: usize) -> Result<E> {
        let levels = self.a.levels.args(ls).to_vec();
        let mut ty = self.global(id, Some(levels))?.1;
        let mut given = vec![];
        for x in self.a.head_args(goal).1 {
            let S::Pi(dom, rest) = self.a.get(ty) else { return Err("expected an order on pairs".into()) };
            given.push((x, dom));
            ty = self.a.sub(rest, x)?;
        }
        let &[(a, _), b, (first, _), (second, second_ty), x, y] = &given[..] else { return Err("expected an order on pairs".into()) };
        let ([x1, x2], [y1, y2]) = (self.components(x, d)?, self.components(y, d)?);
        let less = self.a.apply(first, &[x1, y1])?;
        let less = self.a.beta(less)?;
        let mut e = match self.undoing(|r| r.is_err(), |el| el.is_below(less, d + 1))? {
            Ok(proof) => {
                given.push((proof, less));
                return Ok(self.library_call(HOME, "Lex::first", &given, true)?.0)
            }
            Err(e) if e.is_resource_error() || e.wants_more() => return Err(e),
            Err(e) => e,
        };
        let same = self.a.put(S::Id(a, x1, y1))?;
        let equal = self.undoing(|r| r.is_err(), |el| el.is_equal(a, [x1, y1], same, d))?;
        // A number can also stay below what it was: `f(a - 1, b - 1)`.
        let kept = match equal {
            Ok(equal) => (equal, same),
            Err(_) => match self.at_most(less, d)? {
                Some(most) => {
                    given = vec![b, (second, second_ty), x, y];
                    most
                }
                None => {
                    if !e.message.ends_with(LEFT_TO_RIGHT) { e.message += LEFT_TO_RIGHT; }
                    return Err(e)
                }
            }
        };
        let lemma = if given.len() == 4 { "Lex::at_most" } else { "Lex::second" };
        let less = self.a.apply(second, &[x2, y2])?;
        let less = self.a.beta(less)?;
        let proof = self.is_below(less, d + 1)?;
        given.extend([kept, (proof, less)]);
        Ok(self.library_call(HOME, lemma, &given, true)?.0)
    }

    /// `x ≤ y` and its proof, if `less` is `x < y` for numbers.
    fn at_most(&mut self, less: E, d: usize) -> Result<Option<(E, E)>> {
        let Some([_, _, le, lt]) = self.module.operations() else { return Ok(None) };
        let (S::Global(id, _), args) = self.a.head_args(less) else { return Ok(None) };
        if id != lt { return Ok(None) }
        let le = self.global(le, None)?.0;
        let le = self.a.apply(le, &args)?;
        Ok(self.undoing(|r| r.is_err(), |el| el.decrease(le, d))?.ok().map(|proof| (proof, le)))
    }

    fn is_equal(&mut self, ty: E, [x, y]: [E; 2], goal: E, d: usize) -> Result<E> {
        if self.a.attempt(self.module, x, y, false).is_ok() { return self.a.put(S::Refl(ty, x)) }
        self.decrease(goal, d)
    }

    fn components(&mut self, (x, pair): (E, E), d: usize) -> Result<[E; 2]> {
        let built = self.a.whnf(self.module, x, d)?;
        if let (S::Global(id, _), args) = self.a.head_args(built) && self.module.built_by(id).is_some() && let [_, _, x, y] = args[..] { return Ok([x, y]) }
        Ok([self.project(x, pair, "fst")?.0, self.project(x, pair, "snd")?.0])
    }
}
