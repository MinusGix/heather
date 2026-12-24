//! `a ∈ s`, `s ∪ t`, `s ∩ t`, `s ∖ t` and `s ⊆ t`, as functions declare them:
//!
//! ```text
//! fn FinSet::Has as ∈<A: Compare>(s: FinSet<A>, a: A) → Sort { … }
//! fn FinSet::union as ∪<A: Compare>(s, t: FinSet<A>) → FinSet<A> { … }
//! ```
//!
//! The set comes first in each, as in every method, so that `a ∈ s` is
//! `s.Has(a)`. Its type decides which function is meant, and the other value is
//! then checked against what that one takes.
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

    /// Such a literal where something other than a list is expected.
    pub(super) fn from_listed(&mut self, i: Index, t: E, d: usize) -> Result<Option<E>> {
        if !self.only_listed(i) { return Ok(None) }
        if let Some(w) = self.notated(i) { return self.notation(i, w, Some(t), d).map(|x| Some(x.0)) }
        if self.module.library(LIST, "Operator::FromList").is_none() { return Ok(None) }
        let list = self.module.library(LIST, "List");
        let found = self.a.expose(self.module, t, &|id| Some(id) == list, d)?;
        match self.a.head_of(found) { Global(id, _) if Some(id) != list => {}, _ => return Ok(None) }
        // Without an instance, nothing is left of the search.
        let class = self.tried(|el| {
            let sort = el.a.put(Sort(0))?;
            let item = el.implicit(sort)?;
            el.instance_in(LIST, "FromList", &[t, item])?.ok_or_else(|| "no instance of `FromList`".into())
        })?;
        let Ok(class) = class else { return Ok(None) };
        let make = self.revealed(class, "from_list", d)?;
        let ty = self.neutral_type(make, d)?;
        let ty = self.a.whnf(self.module, ty, d)?;
        let Pi(list, _) = self.a.get(ty) else { return Err("the function of `FromList`".into()) };
        let xs = self.check(i, list, d + 1)?;
        let x = self.a.put(App(make, xs))?;
        self.a.beta(x).map(Some)
    }

    pub(super) fn of_sets(&mut self, sign: &'static str, a: Index, b: Index, expected: Option<E>, d: usize) -> Result<(E, E)> {
        let mut found = self.module.with_sign(sign);
        if found.is_empty() {
            return Err(tactics::err(format!("`{sign}` has no meaning here: nothing that is imported declares it, as `fn name as {sign}(…)` would. `import std::finite;` has the one on finite sets")))
        }
        let at = if sign == MEMBER { [b, a] } else { [a, b] };
        let open = at.map(|x| self.only_listed(x));
        if sign != MEMBER && open == [true, true] {
            let Some(t) = expected.filter(|_| sign != WITHIN) else {
                return Err(tactics::err(format!("nothing here says what `{sign}` joins, since `[…]` can be a list or a set. Write the type of one, as in `([1, 2]: FinSet<ℕ>)`")))
            };
            self.keep_fitting(&mut found, 0, t, d)?;
            let id = self.only_meaning(sign, &found, t)?;
            return self.multiplied(id, at.map(Factor::Open), at, Some(t), d)
        }
        // The one that has a type of its own.
        let first = usize::from(sign != MEMBER && open[0]);
        let (x, t) = self.infer(at[first], d)?;
        if !self.pending.is_empty() { self.resolve_known()?; }
        let t = self.a.zonk(t)?;
        self.keep_fitting(&mut found, 0, t, d)?;
        let id = self.only_meaning(sign, &found, t)?;
        let mut values = at.map(Factor::Open);
        values[first] = Factor::Value(x, t);
        self.multiplied(id, values, at, None, d)
    }

    fn only_meaning(&mut self, sign: &str, found: &[two_types::Times], t: E) -> Result<u32> {
        match found {
            [f] => Ok(f.id),
            [] => {
                let ty = self.format_local(t, self.ctx.len());
                Err(tactics::err(format!("`{sign}` has no meaning on `{ty}`. A function about that type can have it, as `fn name as {sign}(…)`")))
            }
            [f, g, ..] => Err(tactics::err(format!("`{sign}` has two meanings here, `{}` and `{}`", self.module.global_name(f.id), self.module.global_name(g.id)))),
        }
    }
}
