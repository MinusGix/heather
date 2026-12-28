//! `↑x`: the same number in a larger type.
//!
//! ```text
//! fn Rat::of_int as ↑(n: Int) → Rat { … }
//! ```
//!
//! Each function that is declared so is one step. The place where `↑x` stands
//! says which type is wanted, and the shortest way there is taken. The term is
//! the one that calls those functions. From a `Nat`, the function that numerals
//! use is a step to every type that has them, unless it could run out of numbers.
//! See `docs/language/casting-design.md`.
use super::*;
use k1_arena::Tag;

pub(super) const UP: &str = "↑";

/// What tells one type from another here: its name, without what it is applied to.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub(super) enum Kind { Nat, Of(u32), Any }

impl Module {
    /// The types that a function declared `as ↑` goes between, or why it can't be one.
    pub(super) fn step_of(&self, id: u32) -> std::result::Result<(Kind, Kind), &'static str> {
        let modes = self.modes.get(&id).map_or(&[][..], Vec::as_slice);
        let db = self.db.borrow();
        let (mut ty, mut from) = (db.decl_type(id).map_err(|_| "it has no type")?, None);
        let kind = |mut x| loop {
            let node = db.view(x)?;
            match node.tag {
                Tag::App => x = node.children().next()?,
                Tag::Const => return Some(self.named_kind(node.operands[0])),
                Tag::Nat => return Some(Kind::Nat),
                Tag::Var => return Some(Kind::Any),
                _ => return None,
            }
        };
        for i in 0.. {
            let Some(node) = db.view(ty).filter(|n| n.tag == Tag::Pi) else { break };
            let mut parts = node.children();
            let (Some(domain), Some(rest)) = (parts.next(), parts.next()) else { break };
            if from.is_none() && !modes.get(i).is_some_and(|p| matches!(p.mode, Mode::Implicit | Mode::Inst)) { from = Some(domain); }
            ty = rest;
        }
        match (from.and_then(kind), kind(ty)) {
            (Some(from), Some(to)) if from != Kind::Any => Ok((from, to)),
            _ => Err("it goes from one named type to another"),
        }
    }

    /// `u32` is a `BitVec`.
    fn named_kind(&self, mut id: u32) -> Kind {
        let db = self.db.borrow();
        while !self.families.contains_key(&id) && let Some(&Some(body)) = self.definitions.get(id as usize) {
            let mut x = body;
            let next = loop {
                let Some(node) = db.view(x) else { break None };
                match node.tag {
                    Tag::App => match node.children().next() { Some(f) => x = f, None => break None },
                    Tag::Const => break Some(node.operands[0]),
                    Tag::Nat => return Kind::Nat,
                    _ => break None,
                }
            };
            match next { Some(next) if next != id => id = next, _ => break }
        }
        Kind::Of(id)
    }

    /// The function behind `(↑n: Int)`, a constructor.
    pub(super) fn whole_number(&self) -> Option<u32> { self.library("std::num::int::core", "OfNat") }

    fn casts(&self) -> Vec<(u32, Kind, Kind)> {
        let ids = self.notations.iter().filter(|n| n.0 == UP && self.knows(n.1)).map(|n| n.1);
        let mut found: Vec<_> = ids.chain(self.whole_number()).filter_map(|id| self.step_of(id).ok().map(|(from, to)| (id, from, to))).collect();
        found.sort_by_key(|s| s.0);
        found.dedup();
        found
    }

    /// The shortest ways from one type to another. A function to every type of a
    /// class is only taken where there is no other way.
    pub(super) fn ways(&self, from: Kind, to: Kind) -> Vec<Vec<u32>> {
        let casts = self.casts();
        for wanted in [to, Kind::Any] {
            let mut visited = heather_k1::hash::HashSet::default();
            let mut ways = vec![(from, vec![])];
            while !ways.is_empty() {
                let mut found = vec![];
                let mut next = vec![];
                let mut seen: HashMap<Kind, usize> = HashMap::default();
                for (at, way) in &ways {
                    for &(id, src, dst) in &casts {
                        if src != *at { continue }
                        if dst == wanted {
                            let mut path = way.clone();
                            path.push(id);
                            found.push(path);
                        } else if dst != from && !visited.contains(&dst) {
                            let count = seen.entry(dst).or_insert(0);
                            if *count < 4 {
                                *count += 1;
                                let mut path = way.clone();
                                path.push(id);
                                next.push((dst, path));
                            }
                        }
                    }
                }
                if !found.is_empty() { return found }
                visited.extend(seen.keys().copied());
                ways = next;
            }
        }
        vec![]
    }
}

/// How to go up.
enum Way { Numeral, By(Vec<u32>) }

impl Elab<'_, '_> {
    /// The `x` of `↑x`.
    pub(super) fn raised(&self, i: Index) -> Option<Index> {
        let X::Call(h, args) = &self.ast[i].kind else { return None };
        let [x] = args.as_slice() else { return None };
        (self.name(*h)? == UP).then_some(x.kind.value)
    }

    fn kind_of(&mut self, t: E, d: usize) -> Result<Option<Kind>> {
        let t = self.a.whnf(self.module, t, d)?;
        Ok(match self.a.head_of(t) {
            Nat => Some(Kind::Nat),
            Global(id, _) => Some(Kind::Of(id)),
            Var(_) => Some(Kind::Any),
            _ => None,
        })
    }

    /// `3` or `-3`. In `2 ^ n` there is something to work out, and `↑` says in which type.
    fn literal(&self, i: Index) -> bool {
        match self.ast[super::strip_groups(self.ast, i)].kind { X::Nat(_) => true, X::Unary(s::Unary::Neg, x) => self.literal(x), _ => false }
    }

    /// The shortest ways from one type to another.
    fn way_up(&mut self, from: E, to: E, d: usize) -> Result<Vec<Way>> {
        let (Some(a), Some(b)) = (self.kind_of(from, d)?, self.kind_of(to, d)?) else { return Ok(vec![]) };
        if a == Kind::Any { return Ok(vec![]) }
        if a == Kind::Nat && self.counts(to, d)? { return Ok(vec![Way::Numeral]) }
        let mut ways = self.module.ways(a, b);
        // A function to every type of a class has to know this one, and lose nothing there.
        if let Some(&last) = ways.first().and_then(|w| w.last()) && matches!(self.module.step_of(last), Ok((_, Kind::Any)))
            && (a == Kind::Nat || self.ends(to, d)? || !self.reaches(last, to, d)?) { ways.clear(); }
        Ok(ways.into_iter().map(Way::By).collect())
    }

    /// Whether a function to every type of a class gives this one.
    fn reaches(&mut self, id: u32, to: E, d: usize) -> Result<bool> {
        let mark = self.a.mark();
        let (f, ty) = self.global(id, None)?;
        let found = match self.a.get(ty) {
            Pi(sort, rest) if matches!(self.a.get(sort), Sort(_)) => self.class_function(f, sort, rest, to, d)?.is_ok(),
            _ => false,
        };
        self.a.rollback(mark);
        Ok(found)
    }

    /// Whether every `Nat` is a number of this type, and no two are the same
    /// because the type ends.
    fn counts(&mut self, t: E, d: usize) -> Result<bool> {
        Ok(self.declared_by(declared::NUMERAL, t)?.is_some() && !self.ends(t, d)?)
    }

    /// Whether this type has a largest number.
    fn ends(&mut self, t: E, d: usize) -> Result<bool> {
        let Some(found) = self.operator_instance("Literal", &[t])? else { return Ok(false) };
        let limit = self.revealed(found, "limit", d)?;
        let limit = self.a.whnf(self.module, limit, d)?;
        // `None`, or `Some(most)`.
        Ok(self.a.head_args(limit).1.len() == 2)
    }

    /// How to write `↑` before this.
    fn with_arrow(&self, i: Index) -> Option<String> {
        let X::Path(p) = &self.ast[super::strip_groups(self.ast, i)].kind else { return None };
        Some(format!("↑{}", p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::")))
    }

    /// `↑x` where nothing says which type it should have.
    #[cold]
    pub(super) fn nowhere(&mut self, i: Index) -> Box<Error> {
        let span = self.ast[i].span;
        let text = self.raised(i).and_then(|x| self.with_arrow(x));
        let shown = text.as_ref().map_or("this".into(), |text| format!("`{text}`"));
        tactics::err(format!("nothing says which type {shown} should have. Write it, as in `({}: Int)`", text.as_deref().unwrap_or("↑x"))).at(span)
    }

    /// `↑x` where a `t` is expected.
    pub(super) fn cast(&mut self, i: Index, x: Index, t: E, d: usize) -> Result<E> {
        if !self.pending.is_empty() { self.resolve_known()?; }
        let t = self.a.zonk(t)?;
        if self.a.open_head(t) { return Err(self.nowhere(i)) }
        let at = |e: Box<Error>| e.at(self.ast[i].span);
        if self.raised(super::strip_groups(self.ast, x)).is_some() { return Err(at("one `↑` is enough: it takes as many steps as it needs".into())) }
        if self.literal(x) { return Err(at("a number takes its type from its place already, without `↑`".into())) }
        let (value, from) = self.infer(x, d)?;
        if !self.pending.is_empty() { self.resolve_known()?; }
        let from = self.a.zonk(from)?;
        if self.a.open_head(from) {
            let source = self.format_local(from, self.ctx.len());
            return Err(tactics::err(format!("`↑` needs to know what it starts from, and the type here is `{source}`")).at(self.ast[x].span))
        }
        if self.tried(|el| el.a.attempt(el.module, from, t, true))?.is_ok() {
            let ty = self.format_local(t, self.ctx.len());
            return Err(tactics::err(format!("this has the type `{ty}` already, so there is nothing for `↑` to do")).at(self.ast[i].span))
        }
        let ways = self.way_up(from, t, d)?;
        match &ways[..] {
            [way] => self.go_up(i, way, (value, from), t, d),
            [] => Err(self.not_up(from, t, d)?.at(self.ast[i].span)),
            several => {
                let [from, to] = [from, t].map(|t| self.format_local(t, self.ctx.len()));
                let ways: Vec<_> = several.iter().map(|w| self.told_way(w)).collect();
                Err(tactics::err(format!("there are {} shortest ways from `{from}` to `{to}`: {}. Write the one that you mean", ways.len(), ways.join(", and "))).at(self.ast[i].span))
            }
        }
    }

    fn told_way(&self, way: &Way) -> String {
        let Way::By(ids) = way else { return "the numbers".into() };
        ids.iter().map(|&id| format!("`{}`", self.module.global_name(id))).collect::<Vec<_>>().join(" and then ")
    }

    fn go_up(&mut self, i: Index, way: &Way, (mut x, mut ty): (E, E), t: E, d: usize) -> Result<E> {
        let ids = match way {
            Way::Numeral => {
                let mut m = self.declared_by(declared::NUMERAL, t)?.ok_or("numerals")?;
                m.apply(self, &[x])?;
                return self.opened(m.f, d)
            }
            Way::By(ids) => ids,
        };
        for (k, &id) in ids.iter().enumerate() {
            let f = self.global(id, None)?;
            let defaults = self.module.defaults.get(&id).cloned();
            (x, ty) = self.arrange(f, Some(((x, ty), 0)), (&[], &[]), defaults.as_deref(), false, i, d)?;
            if k + 1 == ids.len() { self.equate(ty, t).map_err(|e| self.mismatch(e, t, ty).at(self.ast[i].span))?; }
            // The proof that nothing is lost isn't a part of the value.
            if defaults.is_some_and(|ps| ps.iter().any(|p| p.tactic.is_some())) { x = self.a.unfold(self.module, x)?; }
        }
        Ok(x)
    }

    #[cold]
    fn not_up(&mut self, from: E, to: E, d: usize) -> Result<Box<Error>> {
        let [a, b] = [from, to].map(|t| self.format_local(t, self.ctx.len()));
        if self.kind_of(from, d)? == Some(Kind::Nat) && self.declared_by(declared::NUMERAL, to)?.is_some() && self.ends(to, d)? {
            return Ok(tactics::err(format!("`{b}` has a largest number, so not every `{a}` is one, and `↑` never loses anything. Write the function that you mean, such as `BitVec::of_nat`")))
        }
        // It could go the other way.
        let back = !self.way_up(to, from, d)?.is_empty();
        Ok(tactics::err(if back { format!("`↑` goes from `{b}` to `{a}`, and not back: that could lose something. Write the function that you mean") }
            else { format!("`↑` knows no way from `{a}` to `{b}`") }))
    }

    /// What to add to the message that `found` isn't `expected`.
    #[cold]
    pub(super) fn could_go_up(&mut self, i: Index, expected: E, found: E) -> Option<String> {
        let (expected, found) = (self.a.zonk(expected).ok()?, self.a.zonk(found).ok()?);
        if self.only_numbers(i) || self.a.open_head(expected) || self.a.open_head(found) || self.way_up(found, expected, 0).ok()?.len() != 1 { return None }
        let ty = self.format_local(expected, self.ctx.len());
        Some(match self.with_arrow(i) {
            Some(text) => format!("`{text}` is the same number in `{ty}`"),
            None => format!("With `↑` before it, as in `↑(…)`, it is the same number in `{ty}`"),
        })
    }

    /// The same for `n + i`, where it is `n` that could have a larger type.
    #[cold]
    pub(super) fn could_go_up_first(&mut self, first: Index, t: E, second: Index, mut e: Box<Error>, d: usize) -> Box<Error> {
        if e.message != "type mismatch" || !self.module.tells_all() { return e }
        let Ok(Ok((_, other))) = self.tried(|el| el.infer(second, d)) else { return e };
        if let Some(way) = self.could_go_up(first, other, t) && let Some(shown) = &e.shown && !shown.contains('↑') { e.shown = Some(format!("{shown}\n{way}").into()); }
        e
    }
}
