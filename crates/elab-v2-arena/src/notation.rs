//! Symbols that a function of the library says are its own:
//!
//! ```text
//! fn pow as ^(x: K, n: Nat) → K { … }
//! fn sum as ∑(n: Nat, f: Nat → K) → K { … }
//! fn Bound as |_| <=(x, e: K) → Sort { … }
//! fn append as ++<A>(xs, ys: List<A>) → List<A> { … }
//! fn union as ∪<A: Compare>(s, t: FinSet<A>) → FinSet<A> { … }
//! ```
//!
//! `x ^ n` is then `pow(x, n)`, and there is no second operation. Several
//! functions can have one symbol, and the type decides which is meant. A
//! function about one type, such as the power on `Nat`, comes before one
//! about all types of a class.
//!
//! A type can have a sign: after `struct Rat as ℚ { … }`, `ℚ` is `Rat`. `ℕ` is
//! built in, as `Nat` is.
use super::{*, declared::Meaning};

const POWER: &str = "^";
/// `|x| <= e`.
pub(super) const WITHIN: &str = "|_| <=";
/// The function behind `∑` at this type has terms without a proof.
const OTHER_KIND: &str = "the terms of a sum without proofs";
/// What the parser calls `|x|`.
const BARS: &str = "|x|";
/// `xs ++ ys` is a call of the function, so the values say what its types are.
pub(super) const JOINED: &str = "++";
/// What the parser calls `xs ++ ys`.
pub(super) const CONCAT: &str = "Concat";
/// `Aᵀ`. The parser makes it a call, as for `xs ++ ys`.
pub(super) const TRANSPOSED: &str = "ᵀ";
const SYMBOLS: [&str; 13] = [POWER, "∑", "∏", WITHIN, JOINED, TRANSPOSED, two_types::TIMES, sets::MEMBER, "∪", "∩", "∖", sets::WITHIN, cast::UP];

/// The signs that a type can have.
const KINDS: [&str; 4] = ["ℤ", "ℚ", "ℝ", "ℂ"];

/// Something written with one of the symbols that isn't an operator elsewhere.
#[derive(Clone, Copy)]
pub(super) enum Written { Power(Index, Index), Repeated { op: s::Name, bound: Index, closed: bool, body: Index }, Sets(&'static str, Index, Index), Bars }

impl Module {
    /// Note the symbol that a function was declared with.
    pub(super) fn declare_notation(&mut self, ast: &s::Ast<'_>, h: &s::Header, id: u32) -> Result<()> {
        let Some(op) = ast.syntax.iter().find_map(|note| match note {
            s::Surface::Alias(name, op) if name.span == h.name.span => Some(*op),
            _ => None,
        }) else { return Ok(()) };
        let mut given = h.params.iter().filter(|p| !p.kind.generic && p.kind.mode == Mode::Explicit).count();
        if ast[op.kind] == cast::UP {
            // It can ask for a proof that nothing is lost, if a tactic finds it.
            given -= h.params.iter().filter(|p| ast.defaults.binary_search_by_key(&p.kind.ty.0, |x| x.0.0).is_ok()).count();
        }
        let refuse = |e: String| Err(tactics::err(e).at(op.span));
        let Some(symbol) = SYMBOLS.into_iter().find(|s| *s == ast[op.kind]) else {
            return refuse(format!("a function can't be written as `{}`. A class can declare operators such as `+`, and a function `^`, `∑`, `∏`, `++`, `ᵀ`, `|_| <=`, `∈`, `∪`, `∩`, `∖`, `⊆`, `↑`, or `*` for two types", ast[op.kind]))
        };
        let (takes, values) = if symbol == TRANSPOSED || symbol == cast::UP { (1, "one value") } else { (2, "two values") };
        if given != takes { return refuse(format!("`{symbol}` takes {values}, and this function takes {given}")) }
        if (symbol == two_types::TIMES || sets::SIGNS.contains(&symbol)) && let Some(why) = self.refuses_sign(symbol, id) { return refuse(why) }
        if symbol == cast::UP && let Err(why) = self.step_of(id) { return refuse(format!("a function can only be `↑` if {why}")) }
        self.notations.push((symbol, id));
        let name = self.global_name(id);
        self.delta.designations.push(registry::DesignationRow { op: format!("{}{symbol}", declared::DECLARED), class_sym: name.clone(), method_sym: name });
        Ok(())
    }

    /// The sign that a type was declared with, if it can have it.
    pub(super) fn type_sign(ast: &s::Ast<'_>, h: &s::Header) -> Result<Option<&'static str>> {
        let Some(op) = ast.syntax.iter().find_map(|note| match note {
            s::Surface::Alias(name, op) if name.span == h.name.span => Some(*op),
            _ => None,
        }) else { return Ok(None) };
        let (name, sign) = (ast[h.name.kind], ast[op.kind]);
        if sign == "ℕ" { return Err(tactics::err("`ℕ` is `Nat` already").at(op.span)) }
        let Some(&sign) = KINDS.iter().find(|s| **s == sign) else {
            return Err(tactics::err(format!("a type can't be written as `{sign}`. Every type has one name, and the signs for kinds of numbers are `ℤ`, `ℚ`, `ℝ` and `ℂ`")).at(op.span))
        };
        if !h.params.is_empty() { return Err(tactics::err(format!("`{sign}` stands for one type, and `{name}` has parameters")).at(op.span)) }
        Ok(Some(sign))
    }

    pub(super) fn declare_sign(&mut self, sign: &'static str, id: u32) {
        self.notations.push((sign, id));
        let name = self.global_name(id);
        self.delta.designations.push(registry::DesignationRow { op: format!("{}{sign}", declared::DECLARED), class_sym: name.clone(), method_sym: name });
    }

    /// The type that `ℚ` stands for here.
    pub(super) fn type_with_sign(&self, name: &str) -> Option<u32> {
        if !KINDS.contains(&name) { return None }
        let mut ids = self.notations.iter().filter(|n| n.0 == name && self.knows(n.1)).map(|n| n.1);
        ids.next().filter(|_| ids.next().is_none())
    }

    /// Why a sign has no meaning here.
    pub(super) fn unknown_sign(&self, name: &str) -> Option<String> {
        let sign = KINDS.iter().find(|s| **s == name)?;
        let ids: Vec<_> = self.notations.iter().filter(|n| n.0 == name && self.knows(n.1)).map(|n| format!("`{}`", self.global_name(n.1))).collect();
        Some(if ids.is_empty() { format!("`{sign}` has no meaning here: no type that is imported has this sign") }
            else { format!("`{sign}` has more than one meaning here: {}", ids.join(" and ")) })
    }

    /// The symbol that a declaration has, as its interface says it.
    pub fn notation_of(ast: &s::Ast<'_>, h: &s::Header) -> Option<String> {
        ast.syntax.iter().find_map(|note| match note {
            s::Surface::Alias(name, op) if name.span == h.name.span => Some(ast[op.kind].to_owned()),
            _ => None,
        })
    }

    pub(super) fn import_notation(&mut self, symbol: &str, id: u32) {
        if let Some(symbol) = SYMBOLS.into_iter().chain(KINDS).find(|s| *s == symbol) { self.notations.push((symbol, id)); }
    }

    /// The function that `xs ++ ys` or `Aᵀ` calls, if `name` is one of these.
    pub(super) fn called_by(&self, name: &str) -> Result<Option<u32>> {
        let symbol = match name { CONCAT => JOINED, TRANSPOSED => TRANSPOSED, _ => return Ok(None) };
        let mut ids = self.notations.iter().filter(|n| n.0 == symbol && self.knows(n.1)).map(|n| n.1);
        match (ids.next(), ids.next()) {
            (Some(id), None) => Ok(Some(id)),
            (None, _) if symbol == JOINED => Err(tactics::err("`++` has no meaning here. `import std::data::list::list;` has the one on lists")),
            (None, _) => Err(tactics::err(format!("`{symbol}` has no meaning here: nothing that is imported declares it, as `fn name as {symbol}(…)` would"))),
            (Some(a), Some(b)) => Err(tactics::err(format!("`{symbol}` has two meanings here, `{}` and `{}`", self.global_name(a), self.global_name(b)))),
        }
    }

    /// The symbol to print for a function.
    pub(super) fn symbol_of(&self, id: u32) -> Option<&'static str> {
        self.notations.iter().find(|n| n.1 == id && self.knows(id)).map(|n| n.0)
    }
}

impl Elab<'_, '_> {
    /// Whether one of the symbols was written here.
    pub(super) fn notated(&self, i: Index) -> Option<Written> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        match (self.name(*h)?, args.as_slice()) {
            (POWER, [x, n]) => Some(Written::Power(x.kind.value, n.kind.value)),
            (BARS, [_]) => Some(Written::Bars),
            (name, [a, b]) if let Some(sign) = sets::SIGNS.into_iter().find(|s| *s == name) => Some(Written::Sets(sign, a.kind.value, b.kind.value)),
            // With one `++`, this is a call like any other.
            (CONCAT, [a, b]) if self.module.with_sign(JOINED).len() > 1 => Some(Written::Sets(JOINED, a.kind.value, b.kind.value)),
            ("∑" | "∏", [bound, body]) => self.ast.syntax.iter().find_map(|s| match s {
                s::Surface::Range(x, op, closed) if *x == i =>
                    Some(Written::Repeated { op: *op, bound: bound.kind.value, closed: *closed, body: body.kind.value }),
                _ => None,
            }),
            _ => None,
        }
    }

    pub(super) fn notation(&mut self, i: Index, w: Written, expected: Option<E>, d: usize) -> Result<(E, E)> {
        match w {
            Written::Power(x, n) => self.power(x, n, expected, d),
            Written::Repeated { op, bound, closed, body } => self.repeated(op, bound, closed, body, expected, d),
            Written::Sets(sign, a, b) => self.of_sets(sign, a, b, expected, d).map_err(|e| e.at(self.ast[i].span)),
            Written::Bars => Err(tactics::err("`|x|` alone has no meaning here. `|x| <= e` says that `-e <= x` and `x <= e`").at(self.ast[i].span)),
        }
    }

    /// `x ^ n`. The exponent is always a `Nat`.
    fn power(&mut self, x: Index, n: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let (x, t) = if self.only_numbers(x) { let t = expected.unwrap_or(E::NAT); (self.check(x, t, d)?, t) } else { self.infer(x, d)? };
        let t = self.a.zonk(t)?;
        let n = self.check(n, E::NAT, d)?;
        Ok((self.power_at(x, n, t, d)?, t))
    }

    /// For a function this is the power of its values.
    fn power_at(&mut self, x: E, n: E, t: E, d: usize) -> Result<E> {
        if let Pi(dom, cod) = self.a.get(t) {
            return self.at_each((dom, cod), [(x, false), (n, true)], |el, [x, n], cod| el.power_at(x, n, cod, d))
        }
        let t = if self.is_nat(t, d)? { E::NAT } else { t };
        let f = self.symbol_at(POWER, t, d)?;
        self.a.apply(f, &[x, n])
    }

    /// `∑ i < n, f(i)`, where `i <= n` counts one more.
    fn repeated(&mut self, op: s::Name, bound: Index, closed: bool, body: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let mut n = self.check(bound, E::NAT, d)?;
        if closed { n = self.a.put(Succ(n))?; }
        let claims = self.claims_of_terms(self.ast[op.kind])?;
        if let Some(claim) = claims.iter().flatten().next().copied() {
            if claims.iter().all(Option::is_some) { return self.proved_terms(op, n, claim, body, expected, d) }
            // Some take the proof. The type of the terms says which one this is.
            return match self.tried(|el| el.proved_terms(op, n, claim, body, expected, d))? {
                Ok(found) => Ok(found),
                Err(e) if e.message == OTHER_KIND => self.plain_terms(op, n, body, expected, d),
                Err(e) => self.plain_terms(op, n, body, expected, d).map_err(|_| e),
            }
        }
        self.plain_terms(op, n, body, expected, d)
    }

    /// The sum of terms that are there for all numbers, `f: ℕ → K`.
    fn plain_terms(&mut self, op: s::Name, n: E, body: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        // Numbers alone have the type that is expected of the sum.
        let numbers = matches!(self.ast[body].kind, X::Lambda(_, x) if self.only_numbers(x));
        let (f, item) = if numbers && let Some(t) = expected {
            let item = self.a.shift(t, 1)?;
            let ty = self.a.put(Pi(E::NAT, item))?;
            (self.check(body, ty, d)?, t)
        } else {
            let (f, ty) = self.terms(op, n, body, d)?;
            let ty = self.a.zonk(ty)?;
            let Pi(_, item) = self.a.get(ty) else { return Err("the term of a sum".into()) };
            // The type of the terms doesn't depend on `i`.
            let zero = self.a.put(Zero)?;
            (f, self.a.sub(item, zero)?)
        };
        let item = if self.is_nat(item, d)? { E::NAT } else { item };
        let g = self.symbol_at(self.ast[op.kind], item, d).map_err(|e| e.at(op.span))?;
        Ok((self.a.apply(g, &[n, f])?, item))
    }

    /// For each function that `∑` can stand for here: what its terms get a
    /// proof of, as a function of `n` and `i`. That is `i < n` in
    /// `fn sum as ∑(n: ℕ, f: (i: ℕ) → i < n → K) → K`, and nothing for `f: ℕ → K`.
    fn claims_of_terms(&mut self, symbol: &str) -> Result<Vec<Option<E>>> {
        let ids: Vec<_> = self.module.notations.iter().filter(|n| n.0 == symbol && self.module.knows(n.1)).map(|n| n.1).collect();
        ids.into_iter().map(|id| self.claim_of_terms(id)).collect()
    }

    fn claim_of_terms(&mut self, id: u32) -> Result<Option<E>> {
        let mark = self.a.mark();
        // The claim is about numbers, so it has no universes.
        let (_, mut ty) = self.global(id, Some(vec![0; self.module.arity(id) as usize]))?;
        let mut last = None;
        while let Pi(domain, rest) = self.a.get(ty) { (last, ty) = (Some(domain), rest); }
        let claim = if let Some(f) = last && let Pi(E::NAT, inner) = self.a.get(f) && let Pi(claim, _) = self.a.get(inner)
            && self.a.loose(claim) <= 2 && self.a.unsolved(claim)? == 0 { Some(claim) } else { None };
        let Some(claim) = claim else { self.a.rollback(mark); return Ok(None) };
        let of_i = self.a.put(Lam(E::NAT, claim))?;
        self.a.put(Lam(E::NAT, of_i)).map(Some)
    }

    /// The same for terms that get a proof of `i < n`. Each of them has it, also
    /// one that doesn't use it, so there is one kind of sum.
    fn proved_terms(&mut self, op: s::Name, n: E, claim: E, body: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let X::Lambda(ps, term) = &self.ast[body].kind else { return Err("the terms of a sum".into()) };
        let (&term, name) = (term, ps[0].kind.name.kind);
        let start = self.ctx.len();
        let under_i = self.a.shift(n, 1)?;
        let i = self.a.put(Var(0))?;
        let claim = self.a.apply(claim, &[under_i, i])?;
        let claim = self.a.beta(claim)?;
        self.ctx.push((Some(name), E::NAT));
        if self.module.record_info {
            self.bind_ctx_span(self.ctx.len() - 1, name, ps[0].kind.name.span);
        }
        self.ctx.push((None, claim));
        let (x, item) = if self.only_numbers(term) && let Some(t) = expected {
            let item = self.a.shift(t, 2)?;
            (self.check(term, item, d)?, t)
        } else {
            let (x, t) = self.infer(term, d)?;
            let t = self.a.zonk(t)?;
            if self.a.depends_on(t, 0, 0)? || self.a.depends_on(t, 1, 0)? {
                let (sign, ty) = (self.ast[op.kind], self.format_local(t, self.ctx.len()));
                return Err(tactics::err(format!("the terms of `{sign}` have one type, and this one has the type `{ty}`, which depends on `{}`", self.ast[name])).at(self.ast[term].span))
            }
            let zero = self.a.put(Zero)?;
            let t = self.a.sub(t, zero)?;
            (x, self.a.sub(t, zero)?)
        };
        self.locals.retain(|&i| i < start);
        self.ctx.truncate(start);
        let f = self.a.put(Lam(claim, x))?;
        let f = self.a.binder(Lam(E::NAT, f), Some(name))?;
        let item = if self.is_nat(item, d)? { E::NAT } else { item };
        let g = self.symbol_at(self.ast[op.kind], item, d).map_err(|e| e.at(op.span))?;
        if let Global(id, _) = self.a.head_of(g) { ensure(self.claim_of_terms(id)?.is_some(), OTHER_KIND)?; }
        Ok((self.a.apply(g, &[n, f])?, item))
    }

    /// The terms of a sum up to `n`, as a function of `i`. A proof in one of
    /// them can use `i < n`. The function is about all numbers, so this is only
    /// possible if the proof isn't a part of the term, as in `A[i, j]` for a
    /// matrix that has a value everywhere.
    fn terms(&mut self, op: s::Name, n: E, body: Index, d: usize) -> Result<(E, E)> {
        let (X::Lambda(ps, term), Some([.., lt])) = (&self.ast[body].kind, self.module.operations()) else { return self.infer(body, d) };
        let (&term, [p]) = (term, ps.as_slice()) else { return self.infer(body, d) };
        if !self.may_leave_out(term) { return self.infer(body, d) }
        let (known, open) = (self.facts.len(), self.a.open_count());
        let (mut used, mut closed, mut claim) = (false, true, String::new());
        let found = self.tried(|el| {
            let outer = std::mem::take(&mut el.unfilled);
            let start = el.ctx.len();
            el.ctx.push((Some(p.kind.name.kind), E::NAT));
            if el.module.record_info {
                el.bind_ctx_span(el.ctx.len() - 1, p.kind.name.kind, p.kind.name.span);
            }
            let (lt, i, n) = (el.a.put(Global(lt, 0))?, el.a.put(Var(0))?, el.a.shift(n, 1)?);
            let below = el.a.apply(lt, &[i, n])?;
            claim = el.format_local(below, el.ctx.len());
            let (nothing, mut ty) = (el.a.put(solve::Node::Triv(0))?, E::NAT);
            let x = el.assuming(&[(nothing, below)], None, |el| {
                let (x, t) = el.infer(term, d)?;
                // What it leaves out can't be found later, without this fact.
                for group in el.groups()? { el.fill(&group, false)?; }
                el.resolve_known()?;
                let (x, t) = (el.a.zonk(x)?, el.a.zonk(t)?);
                closed = el.a.unsolved(x)? == 0 && el.a.unsolved(t)? == 0 && el.a.open_count() == open;
                used = el.a.depends_on(x, 0, 0)? || el.a.depends_on(t, 0, 0)?;
                ensure(closed && !used, "the terms of a sum")?;
                ty = el.a.sub(t, nothing)?;
                Ok(x)
            })?;
            el.unfilled = outer;
            el.locals.retain(|&i| i < start);
            el.ctx.truncate(start);
            Ok((el.a.put(Lam(E::NAT, x))?, el.a.put(Pi(E::NAT, ty))?))
        })?;
        self.facts.truncate(known);
        let e = match found { Ok(found) => return Ok(found), Err(e) => e };
        // Without the fact, as a term where something is still open.
        if !closed { return self.infer(body, d) }
        let plain = self.tried(|el| {
            let before = el.unfilled.len();
            let found = el.infer(body, d)?;
            ensure(!used || el.unfilled.len() == before, "the terms of a sum")?;
            Ok(found)
        })?;
        plain.map_err(|_| if used {
            let [op, i] = [op, p.kind.name].map(|x| self.ast[x.kind]);
            let none = if op == "∏" { 1 } else { 0 };
            tactics::err(format!("`{op}` needs a term for every number `{i}`, and this one is only there for `{claim}`. Write `if {claim} {{ … }} else {{ {none} }}`")).at(self.ast[term].span)
        } else { e })
    }

    /// Whether something in this could need a proof that isn't written.
    pub(super) fn may_leave_out(&self, term: Index) -> bool {
        if self.wants_facts(term) { return true }
        let (mut todo, mut stmts) = (vec![term], vec![]);
        while let Some(i) = todo.pop() {
            if let X::Call(h, _) = &self.ast[i].kind && self.notated(i).is_none() {
                match &self.ast[*h].kind {
                    X::Path(p) if p.len() == 1 && self.local(p[0].kind).is_some() => {}
                    _ => return true,
                }
            }
            condition::parts(self.ast, i, &mut todo, &mut stmts);
        }
        false
    }

    /// The `x` of `|x|`.
    pub(super) fn bars(&self, i: Index) -> Option<Index> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        let [x] = args.as_slice() else { return None };
        (self.name(*h)? == BARS).then_some(x.kind.value)
    }

    /// `|x| <= e`.
    pub(super) fn within(&mut self, x: Index, e: Index, d: usize) -> Result<(E, E)> {
        let (x, e, carrier) = self.operands(x, e, None, d)?;
        let f = self.symbol_at(WITHIN, carrier, d)?;
        Ok((self.a.apply(f, &[x, e])?, self.a.put(Sort(0))?))
    }

    /// The function that a symbol stands for at a type, with the type and its
    /// instance given.
    fn symbol_at(&mut self, symbol: &str, carrier: E, d: usize) -> Result<E> {
        let shown = if symbol == WITHIN { "|x| <= e" } else { symbol };
        let carrier = self.a.zonk(carrier)?;
        let mut ids: Vec<_> = self.module.notations.iter().filter(|n| n.0 == symbol && self.module.knows(n.1)).map(|n| n.1).collect();
        ids.sort_by_key(|&id| self.module.age_of(&[id]));
        if ids.is_empty() {
            let hidden = self.module.notations.iter().find(|n| n.0 == symbol).and_then(|n| self.module.keeper(n.1));
            return Err(tactics::err(match hidden {
                Some(home) => format!("`{shown}` has no meaning here: the function that declares it is private to `{home}`"),
                None => format!("`{shown}` has no meaning here: nothing that is imported declares it, as `fn name as {symbol}(…)` would"),
            }))
        }
        let mut needed = None;
        let mut found: Vec<Meaning> = vec![];
        // One about this type alone comes first. What isn't taken leaves nothing
        // behind, not even the universe that it was tried at.
        let (mut alone, mut general) = (None, vec![]);
        for id in ids {
            let mark = self.a.mark();
            let (f, ty) = self.global(id, None)?;
            if let Pi(sort, _) = self.a.get(ty) && let Sort(_) = self.a.get(sort) { general.push(id); }
            else if self.is_about(ty, carrier)? {
                let new = Meaning::from((f, ty), vec![id]);
                alone = Some(match alone { None => new, Some(old) => self.one_meaning(shown, carrier, old, new)? });
                continue
            }
            self.a.rollback(mark);
        }
        for id in general {
            let mark = self.a.mark();
            let (f, ty) = self.global(id, None)?;
            let Pi(sort, rest) = self.a.get(ty) else { unreachable!() };
            match self.class_function(f, sort, rest, carrier, d)? {
                Ok(((f, ty), by)) => found.push(Meaning::from((f, ty), [vec![id], by].concat())),
                Err(class) => { self.a.rollback(mark); needed = needed.or(class); }
            }
        }
        if let Some(mut alone) = alone {
            for other in found { alone = self.own_or_made(shown, carrier, Some(alone), other)?; }
            return Ok(alone.f)
        }
        let ty = |el: &mut Self| el.format_local(carrier, el.ctx.len());
        match &found[..] {
            [one] => Ok(one.f),
            [] => {
                let ty = ty(self);
                Err(tactics::err(match needed {
                    Some(class) => format!("`{shown}` needs a type with an instance of `{class}`, and `{ty}` has none here"),
                    None => format!("`{shown}` has no meaning for `{ty}`"),
                }))
            }
            [a, b, ..] => {
                let (a, b, ty) = (self.module.global_name(a.by[0]), self.module.global_name(b.by[0]), ty(self));
                Err(instance::two_meanings(format!("`{shown}` has two meanings for `{ty}`, `{a}` and `{b}`")))
            }
        }
    }

    // A function about all types of a class. If this isn't one of them, the
    // name of the class.
    #[allow(clippy::type_complexity)]
    pub(super) fn class_function(&mut self, f: E, sort: E, rest: E, carrier: E, d: usize) -> Result<std::result::Result<((E, E), Vec<u32>), Option<String>>> {
        let level = self.carrier_level(carrier, d)?;
        let own = self.a.put(Sort(level))?;
        if let Err(e) = self.a.attempt(self.module, sort, own, false) {
            return if e.is_resource_error() { Err(e) } else { Ok(Err(None)) };
        }
        let mut f = self.a.put(App(f, carrier))?;
        let (mut ty, mut by) = (self.a.sub(rest, carrier)?, vec![]);
        loop {
            ty = self.a.whnf(self.module, ty, d)?;
            let Pi(class, rest) = self.a.get(ty) else { return Ok(Err(None)) };
            let Global(id, _) = self.a.head_of(class) else { break };
            if !self.module.families.get(&id).is_some_and(|f| f.class) { break }
            let instance = match self.instance_from(class) {
                Ok((x, used)) => { by.extend(used); x }
                Err(e) if e.is_resource_error() => return Err(e),
                Err(_) => return Ok(Err(Some(self.module.families[&id].owner.clone()))),
            };
            f = self.a.put(App(f, instance))?;
            ty = self.a.sub(rest, instance)?;
        }
        Ok(Ok(((f, ty), by)))
    }

    // Whether a function without type parameters gives a value of this type, or
    // is a statement about one.
    fn is_about(&mut self, ty: E, carrier: E) -> Result<bool> {
        let Pi(first, _) = self.a.get(ty) else { return Ok(false) };
        let mut result = ty;
        while let Pi(_, rest) = self.a.get(result) { result = rest; }
        let own = if matches!(self.a.get(result), Sort(_)) { first } else { result };
        if !self.a.is_ground(own) { return Ok(false) }
        match self.a.attempt(self.module, own, carrier, false) {
            Ok(()) => Ok(true),
            Err(e) if e.is_resource_error() => Err(e),
            Err(_) => Ok(false),
        }
    }
}
