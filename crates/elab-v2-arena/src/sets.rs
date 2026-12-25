//! `a ∈ s`, `s ∪ t`, `s ∩ t`, `s ∖ t` and `s ⊆ t`, as functions declare them:
//!
//! ```text
//! fn FinSet::has as ∈<A: Compare>(s: FinSet<A>, a: A) → Bool { … }
//! fn FinSet::union as ∪<A: Compare>(s, t: FinSet<A>) → FinSet<A> { … }
//! ```
//!
//! The type of the set decides which function is meant, and the other value is
//! then checked against what that one takes. For `∈` the set is the first value
//! whose type has a name, so `Mem(x: A, xs: List<A>)` can have the sign too.
//! The function can give a proposition or a test ([Elab::as_claim]).
//!
//! `[a, b, c]` is a list, unless something else is expected and an instance of
//! `Operator::FromList` says how that is made from a list.
use super::*;
use loops::LIST;
use two_types::Factor;

pub(super) const MEMBER: &str = "∈";
pub(super) const WITHIN: &str = "⊆";
pub(super) const SIGNS: [&str; 5] = [MEMBER, "∪", "∩", "∖", WITHIN];

impl Elab<'_, '_> {
    /// Whether this is `[a, b, c]` or `[]`, and not a call of a constructor. A
    /// literal inside another one is only its own.
    fn is_listed(&self, i: Index) -> bool {
        let (head, name) = match &self.ast[i].kind { X::Call(h, _) => (*h, "Cons"), X::Path(_) => (i, "Nil"), _ => return false };
        if self.name(head) != Some(name) { return false }
        let span = self.ast[head].span;
        let at = self.ast.tokens.partition_point(|t| t.span.start < span.start);
        self.ast.tokens.get(at).is_some_and(|t| t.kind == s::Kind::LBracket && t.span.start == span.start && (name == "Nil" || t.span == span))
    }

    /// Whether only such literals are written here, so that nothing tells what
    /// they are meant to be.
    pub(super) fn only_listed(&self, i: Index) -> bool {
        match self.ast[i].kind {
            X::Group(x) => self.only_listed(x),
            X::Path(_) | X::Call(..) => self.is_listed(i)
                || matches!(self.notated(i), Some(notation::Written::Sets("∪" | "∩" | "∖", a, b)) if self.only_listed(a) && self.only_listed(b)),
            _ => false,
        }
    }

    /// Whether this is a literal that goes on with something else, `[a, ..rest]`. Any
    /// other one ends with its own `]`, where the tree has a `Nil`.
    pub(super) fn has_rest(&self, i: Index) -> bool {
        let mut at = super::strip_groups(self.ast, i);
        if !self.is_listed(at) { return false }
        while let X::Call(head, args) = &self.ast[at].kind && self.name(*head) == Some("Cons") && let [_, rest] = &args[..] { at = rest.kind.value; }
        let X::Path(_) = &self.ast[at].kind else { return true };
        let end = self.ast[at].span.start;
        let token = self.ast.tokens.partition_point(|t| t.span.start < end);
        !matches!(self.ast.tokens.get(token), Some(t) if t.span.start == end && matches!(t.kind, s::Kind::LBracket | s::Kind::RBracket))
    }

    /// Whether `[a, b]` can be something other than a list.
    pub(super) fn others_from_lists(&self) -> bool { self.module.library(LIST, "Operator::FromList").is_some() }

    /// Such a literal where something other than a list is expected.
    pub(super) fn made_from_list(&mut self, i: Index, t: E, d: usize) -> Result<Option<E>> {
        if !self.only_listed(i) { return Ok(None) }
        if let Some(w) = self.notated(i) { return self.notation(i, w, Some(t), d).map(|x| Some(x.0)) }
        if !self.others_from_lists() { return Ok(None) }
        let list = self.module.library(LIST, "List");
        let found = self.a.expose(self.module, t, &|id| Some(id) == list, d)?;
        match self.a.head_of(found) { Global(id, _) if Some(id) != list => {}, _ => return Ok(None) }
        let class = self.tried(|el| {
            let sort = el.a.put(Sort(0))?;
            let item = el.implicit(sort)?;
            el.instance_in(LIST, "FromList", &[t, item])?.ok_or_else(|| "no instance of `FromList`".into())
        })?;
        let Ok((instance, class)) = class else { return Ok(None) };
        // The function itself can be written out, and then nothing in it says its type.
        let (make, ty) = self.project(instance, class, "from_list")?;
        let make = self.opened(make, d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let Pi(list, _) = self.a.get(ty) else { return Err("the function of `FromList`".into()) };
        let xs = self.check(i, list, d + 1)?;
        let fits = self.revealed((instance, class), "fits", d)?;
        let proof = self.fitting([fits, xs, t], i, d)?;
        let x = self.a.apply(make, &[xs, proof])?;
        let x = self.a.beta(x)?;
        self.a.zonk(x).map(Some)
    }

    /// A proof that `xs` fits `t`, as the instance asks for it. How long the list
    /// is can also say what a size is that isn't known yet.
    fn fitting(&mut self, [fits, xs, t]: [E; 3], i: Index, d: usize) -> Result<E> {
        let bound = self.a.apply(fits, &[xs])?;
        let bound = self.a.beta(bound)?;
        let shown = self.a.whnf(self.module, bound, d)?;
        if let Unit(level) = self.a.get(shown) { return self.a.put(Triv(level)) }
        if let Id(ty, a, b) = self.a.get(shown) && let Some(n) = self.count_of(a, d)? {
            let known = self.a.number(vec![n])?;
            let known = self.a.put(known)?;
            if self.tried(|el| el.equate(known, b))?.is_ok() { return self.a.put(Refl(ty, b)) }
            if let Some(m) = self.count_of(b, d)? {
                let t = self.format_local(t, self.ctx.len());
                return Err(tactics::err(format!("this list has {n} item{}, and `{t}` takes {m}", if n == 1 { "" } else { "s" })).at(self.ast[i].span))
            }
        }
        self.by_call("omega", &[], bound, d).map_err(|mut e| {
            // Nothing in the source says that this needs a tactic.
            if e.message == tactics::SYNC { self.module.asked.set(true) }
            if e.message.starts_with("omega: ") {
                let t = self.format_local(t, self.ctx.len());
                e.message = format!("nothing here shows that this list fits `{t}`: {}", &e.message[7..])
            }
            e.at(self.ast[i].span)
        })
    }

    /// The number that this computes to, one step at a time.
    fn count_of(&mut self, mut x: E, d: usize) -> Result<Option<u64>> {
        for n in 0.. {
            x = self.a.whnf(self.module, x, d)?;
            match self.a.get(x) {
                Succ(before) => x = before,
                Zero => return Ok(Some(n)),
                node => return Ok(match self.a.words(node).as_deref() { Some([]) => Some(n), Some([m]) => n.checked_add(*m), _ => None }),
            }
        }
        Ok(None)
    }

    pub(super) fn of_sets(&mut self, sign: &'static str, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        if sign == MEMBER {
            let (id, whole, s) = self.sign_of_member(b, d)?;
            let order = |x, y| if whole == 0 { [x, y] } else { [y, x] };
            return self.multiplied(id, order(s, Factor::Open(a)), if whole == 0 { [b, a] } else { [a, b] }, None, d)
        }
        let mut found = self.meanings(sign)?;
        let at = [a, b];
        if sign == notation::JOINED && let Some(t) = expected {
            let mut fitting = found.clone();
            self.keep_fitting(&mut fitting, 0, t, d)?;
            if let [f] = fitting[..] { return self.multiplied(f.id, at.map(Factor::Open), at, Some(t), d) }
        }
        let open = at.map(|x| self.only_listed(x));
        if open == [true, true] {
            if sign == notation::JOINED && let Some(id) = self.module.joins_lists() { return self.multiplied(id, at.map(Factor::Open), at, None, d) }
            let Some(t) = expected.filter(|_| sign != WITHIN) else {
                return Err(tactics::err(format!("nothing here says what `{sign}` joins, since `[…]` can be a list or a set. Write the type of one, as in `([1, 2]: FinSet<ℕ>)`")))
            };
            self.keep_fitting(&mut found, 0, t, d)?;
            let id = self.only_meaning(sign, &found, t)?.id;
            return self.multiplied(id, at.map(Factor::Open), at, Some(t), d)
        }
        // The one that has a type of its own.
        let first = usize::from(open[0]);
        let (x, t) = self.typed(at[first], d)?;
        self.keep_fitting(&mut found, 0, t, d)?;
        let id = self.only_meaning(sign, &found, t)?.id;
        let mut values = at.map(Factor::Open);
        values[first] = Factor::Value(x, t);
        self.multiplied(id, values, at, None, d)
    }

    fn meanings(&self, sign: &str) -> Result<Vec<two_types::Times>> {
        let found = self.module.with_sign(sign);
        if found.is_empty() {
            return Err(tactics::err(format!("`{sign}` has no meaning here: nothing that is imported declares it, as `fn name as {sign}(…)` would. `import std::finite;` has the one on finite sets")))
        }
        Ok(found)
    }

    /// The function that `x ∈ s` is a call of, which of its values `s` is, and `s`.
    fn sign_of_member(&mut self, s: Index, d: usize) -> Result<(u32, usize, Factor)> {
        let mut found = self.meanings(MEMBER)?;
        let (x, t) = self.typed(s, d)?;
        self.keep_fitting_at(&mut found, two_types::Times::whole, t, d)?;
        let f = self.only_meaning(MEMBER, &found, t)?;
        Ok((f.id, f.whole(), Factor::Value(x, t)))
    }

    /// What `i` is in `i < n` or in `i ∈ s`: a value like `n`, or one that `s` can have.
    pub(super) fn ranged(&mut self, test: Index, d: usize) -> Result<E> {
        let s = match &self.ast[test].kind {
            X::Binary(_, _, n) => return Ok(self.typed(*n, d)?.1),
            X::Call(_, args) => args[1].kind.value,
            _ => return Err("the range of a bound variable".into()),
        };
        let (id, whole, value) = self.sign_of_member(s, d)?;
        let mut of = None;
        let values = if whole == 0 { [value, Factor::Open(s)] } else { [Factor::Open(s), value] };
        // No type mentions the value itself, so anything can stand for it.
        self.applied_to(id, values, [s, s], |_, _, dom| { of = Some(dom); Ok(E::NAT) }, d)?;
        self.a.zonk(of.ok_or("a function with two values")?)
    }

    fn typed(&mut self, i: Index, d: usize) -> Result<(E, E)> {
        let (x, t) = self.infer(i, d)?;
        if !self.pending.is_empty() { self.resolve_known()?; }
        Ok((x, self.a.zonk(t)?))
    }

    /// The function for this type. What the file itself declares comes first, and
    /// otherwise there is only one: a second is an error, so that no import
    /// changes what a sign means.
    fn only_meaning<'t>(&mut self, sign: &str, found: &'t [two_types::Times], t: E) -> Result<&'t two_types::Times> {
        let mut own = found.iter().filter(|f| self.module.names.own(f.id));
        if let (Some(f), None) = (own.next(), own.next()) { return Ok(f) }
        match found {
            [f] => Ok(f),
            [] => {
                let ty = self.format_local(t, self.ctx.len());
                Err(tactics::err(format!("`{sign}` has no meaning on `{ty}`. A function about that type can have it, as `fn name as {sign}(…)`")))
            }
            [f, g, ..] => Err(tactics::err(format!("`{sign}` has two meanings here, `{}` and `{}`", self.module.global_name(f.id), self.module.global_name(g.id)))),
        }
    }
}
