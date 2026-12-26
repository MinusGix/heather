//! Proofs that a call leaves out, found among the hypotheses in scope. See
//! `docs/language/proofs-from-scope-design.md`.
//!
//! This only looks at holes that matching left open, so it can't change what a
//! term means that is complete without it. What it finds is always a name that
//! could have been written there. It uses no lemmas, and no tactics but the one
//! that a parameter names for itself, as `h: 0 < n := by omega` does.
use super::*;
use heather_k1::hash::HashSet;
use solve::MetaId;
use std::rc::Rc;

/// How many hypotheses to try for statements that depend on each other.
const TRIES: usize = 200;

/// An argument that was left out, or written as `_`.
#[derive(Clone)]
pub(super) struct Unfilled {
    pub source: Index,
    pub ty: E,
    pub hole: E,
    /// Whether only the statement matters, since this goes to a theorem. In a
    /// function the proof is a part of the value.
    pub proof: bool,
    pub ctx: Vec<(Option<SymId>, E)>,
    pub lets: Vec<(Option<SymId>, usize, E, E)>,
    pub locals: Vec<usize>,
    /// What to run if nothing in scope fits.
    pub tactic: Option<Rc<str>>,
    /// What the function calls this argument.
    pub name: Option<String>,
}

/// Something in scope, with its value and its type. The condition of an `if`
/// or a loop has no name, nor has the proof of `i < n` after `∀ i < n`.
#[derive(Clone, Copy)]
struct Known {
    name: Option<SymId>,
    value: E,
    ty: E,
}

struct Search<'s> {
    open: &'s [Unfilled],
    /// The hypothesis that each of them got.
    picked: Vec<Option<SymId>>,
    tries: usize,
    /// Whether the statements matter, and not only the values in functions.
    stated: bool,
    /// Look for an answer that differs from this one.
    other: Option<Vec<Print>>,
    /// Where a tactic failed, and why.
    failed: Option<(usize, String)>,
    /// The declaration has to begin again, with what a tactic needs.
    again: Option<Box<Error>>,
}

/// Tells terms apart, also after they were undone. It leaves out universes.
type Print = [u64; 2];

pub(super) enum Found {
    One,
    None(Option<(usize, String)>),
    /// Two hypotheses for one of the holes, which say different things.
    Many(usize, SymId, SymId),
}

/// What a tactic has to do without.
enum Open {
    Nothing,
    /// A hypothesis isn't known, and why.
    Nearby(String),
    /// Something in the goal isn't known.
    Needed(Box<Error>),
}

impl Arena {
    pub(super) fn fingerprint(&mut self, x: E, memo: &mut HashMap<E, Print>, d: usize) -> Result<Print> {
        use std::hash::{Hash, Hasher};
        if let Some(&found) = memo.get(&x) { return Ok(found) }
        self.tick(d)?;
        let node = self.get(x);
        let mut parts = vec![];
        for y in node.children() { parts.push(self.fingerprint(y, memo, d + 1)?); }
        let found = [1u64, 2].map(|seed| {
            let mut h = heather_k1::hash::Fixed::default();
            seed.hash(&mut h);
            std::mem::discriminant(&node).hash(&mut h);
            match node {
                Var(i) | Global(i, _) | solve::Node::Rec(i, _) => i.hash(&mut h),
                Meta(m) => m.index().hash(&mut h),
                Lit(n) => n.hash(&mut h),
                solve::Node::Big(i) => self.big_number(i).hash(&mut h),
                _ => {}
            }
            parts.hash(&mut h);
            h.finish()
        });
        memo.insert(x, found);
        Ok(found)
    }
}

impl Elab<'_, '_> {
    /// Remember a hole that nothing filled so far.
    pub(super) fn leave_open(&mut self, source: Index, ty: E, hole: E, proof: bool, tactic: Option<Rc<str>>) {
        if self.open_holes { return }
        self.unfilled.push(Unfilled { source, ty, hole, proof, tactic, name: None, ctx: self.ctx.clone(), lets: self.lets.clone(), locals: self.locals.clone() });
    }

    /// An argument that the call at `source` leaves to a tactic.
    pub(super) fn proved_later(&mut self, source: Index, (ty, rest): (E, Rest<'_>), tactic: Rc<str>) -> Result<E> {
        let hole = self.implicit(ty)?;
        let proof = self.proving && !self.gives_data(rest);
        self.leave_open(source, ty, hole, proof, Some(tactic));
        Ok(hole)
    }

    /// Fill the proofs that are still open at the end of a declaration, and
    /// report the first hole that is left.
    pub(super) fn all_filled(&mut self) -> Result<()> {
        // What waits for a proof can't be compared before it is found.
        let mut stuck = false;
        if !self.unfilled.is_empty() {
            for group in self.groups()? { stuck |= !matches!(self.fill(&group, false)?, Found::One); }
        }
        if self.a.open_count() != 0 && let Err(e) = self.a.match_waiting(self.module) {
            let about = self.a.failed.take().filter(|_| e.message == "type mismatch" && self.module.tells_all());
            return Err(match about { Some(about) => self.mismatch_at(e, &about), None => e })
        }
        if stuck {
            for group in self.groups()? {
                match self.fill(&group, false)? {
                    Found::One => {}
                    Found::None(why) => return Err(self.missing(&group, why)?),
                    Found::Many(i, a, b) => return Err(self.both_fit(&group[i], a, b)),
                }
            }
        }
        self.unfilled.clear();
        Ok(())
    }

    /// Fill what a statement leaves out, where that is certain before its proof
    /// begins. So a goal shows `f(i, _)` with its proof, and not an open hole.
    pub(super) fn fill_statement(&mut self) -> Result<()> {
        for group in self.groups()? { self.fill(&group, true)?; }
        Ok(())
    }

    /// Most tactics need finished statements. Fill the holes in the goal and in
    /// the hypotheses, where only one choice is possible, and then run this.
    /// `ground` can fill the others by itself, so they only matter if it fails.
    pub(super) fn with_filled<T>(&mut self, needs: &[E], run: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let open = self.fill_for_tactic(needs)?;
        let mut result = run(self);
        let Err(e) = &mut result else { return result };
        if e.is_resource_error() || e.wants_more() { return result }
        match open {
            Open::Needed(missing) => return Err(missing),
            Open::Nearby(why) => {
                // Other code compares the message itself.
                let text = e.shown.as_deref().unwrap_or(&e.message);
                e.shown = Some(format!("{text}\nnot all of the hypotheses are known: {why}").into());
            }
            Open::Nothing => {}
        }
        result
    }

    fn fill_for_tactic(&mut self, needs: &[E]) -> Result<Open> {
        if self.unfilled.is_empty() || self.open_holes { return Ok(Open::Nothing) }
        let mut wanted = HashSet::default();
        for &x in needs { wanted.extend(self.a.open_holes(x)?); }
        let mut near = wanted.clone();
        for i in 0..self.ctx.len() { near.extend(self.a.open_holes(self.ctx[i].1)?); }
        for i in 0..self.lets.len() {
            let (.., value, ty) = self.lets[i];
            near.extend(self.a.open_holes(value)?);
            near.extend(self.a.open_holes(ty)?);
        }
        if near.is_empty() { return Ok(Open::Nothing) }
        let mut open = Open::Nothing;
        for group in self.groups()? {
            let holes = self.holes_of(&group)?;
            if !holes.iter().any(|m| near.contains(m)) { continue }
            let needed = holes.iter().any(|m| wanted.contains(m));
            let error = match self.fill(&group, true)? {
                Found::Many(i, a, b) => self.both_fit(&group[i], a, b),
                // Data is found by matching or by the tactic, which can say more.
                Found::None(why) if needed && self.has_statement(&group)? => self.elsewhere(|el| el.missing(&group, why))?,
                _ => continue,
            };
            if matches!(open, Open::Needed(_)) { continue }
            if needed { open = Open::Needed(error); } else { open = Open::Nearby(error.message.to_string()); }
        }
        Ok(open)
    }

    /// The holes that are still open, those together that depend on each other.
    pub(super) fn groups(&mut self) -> Result<Vec<Vec<Unfilled>>> {
        let mut groups: Vec<(HashSet<MetaId>, Vec<Unfilled>)> = vec![];
        for x in self.unfilled.clone() {
            let found = self.a.whnf(self.module, x.hole, 0)?;
            if !self.a.open_head(found) { continue }
            let mut holes: HashSet<_> = self.holes_of(std::slice::from_ref(&x))?.into_iter().collect();
            let mut all = vec![];
            let mut at = groups.len();
            for i in (0..groups.len()).rev() {
                if groups[i].0.is_disjoint(&holes) { continue }
                let (more, mut before) = groups.remove(i);
                holes.extend(more);
                before.append(&mut all);
                (all, at) = (before, i);
            }
            all.push(x);
            groups.insert(at, (holes, all));
        }
        Ok(groups.into_iter().map(|g| g.1).collect())
    }

    fn holes_of(&mut self, open: &[Unfilled]) -> Result<Vec<MetaId>> {
        let mut holes = vec![];
        for x in open {
            holes.extend(self.a.open_holes(x.hole)?);
            holes.extend(self.a.open_holes(x.ty)?);
        }
        Ok(holes)
    }

    /// Fill all of these, or none.
    pub(super) fn fill(&mut self, open: &[Unfilled], stated: bool) -> Result<Found> {
        self.elsewhere(|el| el.fill_here(open, stated))
    }

    fn fill_here(&mut self, open: &[Unfilled], stated: bool) -> Result<Found> {
        let start = || Search { open, picked: vec![None; open.len()], tries: 0, stated, other: None, failed: None, again: None };
        let mut first = start();
        // Where the choice shows, look for another one before keeping it.
        if stated || open.iter().any(|x| !x.proof) {
            let undo = |r: &Result<_>| !matches!(r, Ok(Some((_, false))));
            let found = self.undoing(undo, |el| {
                if !el.search(&mut first)? { return Ok(None) }
                Ok(Some((el.outcome(&first)?, first.picked.iter().any(Option::is_some))))
            })??;
            if let Some(e) = first.again { self.module.asked.set(true); return Err(e) }
            let Some((outcome, chosen)) = found else { return Ok(Found::None(first.failed)) };
            if !chosen { return Ok(Found::One) }
            let mut second = Search { other: Some(outcome), ..start() };
            if self.peeked(|el| el.search(&mut second))? {
                let differs = |i: &usize| first.picked[*i].is_some() && second.picked[*i].is_some() && first.picked[*i] != second.picked[*i];
                if let Some(i) = (0..open.len()).find(differs) && let (Some(a), Some(b)) = (first.picked[i], second.picked[i]) {
                    return Ok(Found::Many(i, a, b))
                }
            }
            if let Some(e) = second.again { self.module.asked.set(true); return Err(e) }
            first = start();
        }
        let found = self.search(&mut first)?;
        if let Some(e) = first.again { self.module.asked.set(true); return Err(e) }
        Ok(if found { Found::One } else { Found::None(first.failed) })
    }

    /// Everything that a choice of hypotheses can change. Two proofs of one
    /// statement don't count, although in a function the values differ.
    fn outcome(&mut self, s: &Search<'_>) -> Result<Vec<Print>> {
        let (mut out, mut memo) = (vec![], HashMap::default());
        for x in s.open {
            *self.ctx = x.ctx.clone();
            let stmt = self.is_statement(x)?;
            for (term, shows) in [(x.ty, s.stated || (!x.proof && stmt)), (x.hole, (!x.proof || s.stated) && !stmt)] {
                if !shows { continue }
                let term = self.a.zonk(term)?;
                out.push(self.a.fingerprint(term, &mut memo, 0)?);
            }
        }
        Ok(out)
    }

    /// Fill the hole whose statement is known best, and then the others. If
    /// they can't be filled, go back and try the next hypothesis.
    fn search(&mut self, s: &mut Search<'_>) -> Result<bool> {
        let (mut best, mut left) = (None, false);
        for (i, x) in s.open.iter().enumerate() {
            let found = self.a.whnf(self.module, x.hole, 0)?;
            if !self.a.open_head(found) { continue }
            left = true;
            *self.ctx = x.ctx.clone();
            if x.tactic.is_none() && !self.is_statement(x)? { continue }
            let unknown = self.a.unsolved(x.ty)?;
            if best.is_none_or(|(least, _)| unknown < least) { best = Some((unknown, i)); }
        }
        let Some((unknown, i)) = best else {
            // Data is only ever found by matching.
            if left { return Ok(false) }
            let now = if s.other.is_some() { Some(self.outcome(s)?) } else { None };
            return Ok(now.is_none() || now != s.other)
        };
        let x = &s.open[i];
        *self.ctx = x.ctx.clone();
        let known = if !x.tactic.as_deref().is_some_and(tactics::reads_scope) && self.is_statement(x)? { self.known_names(x)? } else { vec![] };
        let goal = self.a.zonk(x.ty)?;
        // What an instance says is there to be read. To compare it as it is
        // would unfold the instance, which can have a whole loop in it.
        let goal = self.a.stated(self.module, goal, 0)?;
        let mut fits = false;
        // The same relation first. Another name for it is only looked through
        // when the statement is known in full.
        for same in [true, false] {
            if !same && unknown != 0 { break }
            for k in &known {
                if self.same_relation(k.ty, goal) != same { continue }
                if s.tries == TRIES { return Ok(false) }
                s.tries += 1;
                *self.ctx = x.ctx.clone();
                let result = self.tried(|el| {
                    el.equate(k.ty, goal)?;
                    el.equate(x.hole, k.value)?;
                    fits = true;
                    s.picked[i] = k.name;
                    ensure(el.search(s)?, "type mismatch")
                })?;
                if result.is_ok() { return Ok(true) }
                if s.again.is_some() { return Ok(false) }
            }
        }
        // `h: P` says `∥P∥`, and the other way round if `P` can be tested.
        if !fits && unknown == 0 {
            for k in &known {
                *self.ctx = x.ctx.clone();
                let Some(proof) = self.across_bars((k.value, k.ty), goal, 0)? else { continue };
                fits = true;
                s.picked[i] = k.name;
                let result = self.tried(|el| {
                    el.equate(x.hole, proof)?;
                    ensure(el.search(s)?, "type mismatch")
                })?;
                if result.is_ok() { return Ok(true) }
                if s.again.is_some() { return Ok(false) }
            }
        }
        s.picked[i] = None;
        // `len(xs) = ?n` says itself what `n` is.
        if x.tactic.is_some() && !fits && let Id(ty, a, b) = self.a.get(goal) && self.a.open_head(a) != self.a.open_head(b) {
            let result = self.tried(|el| {
                el.equate(a, b)?;
                let proof = el.a.put(Refl(ty, a))?;
                el.equate(x.hole, proof)?;
                ensure(el.search(s)?, "type mismatch")
            })?;
            if result.is_ok() { return Ok(true) }
        }
        let Some(tactic) = x.tactic.as_deref().filter(|_| unknown == 0 && !fits) else { return Ok(false) };
        let result = self.tried(|el| {
            let proof = el.run_default(x, goal, tactic).inspect_err(|e| {
                if e.wants_more() {
                    s.again = Some(e.clone());
                } else {
                    s.failed = Some((i, e.shown.as_deref().unwrap_or(&e.message).to_owned()));
                }
            })?;
            *el.ctx = x.ctx.clone();
            el.equate(x.hole, proof)?;
            ensure(el.search(s)?, "type mismatch")
        })?;
        Ok(result.is_ok())
    }

    /// Run the tactic of a parameter where the call was.
    fn run_default(&mut self, x: &Unfilled, goal: E, tactic: &str) -> Result<E> {
        self.module.asked.set(true);
        // It works where the call was, and none of the other holes matter.
        let open = std::mem::take(&mut self.unfilled);
        let outer = (std::mem::replace(self.ctx, x.ctx.clone()), std::mem::replace(&mut self.lets, x.lets.clone()),
            std::mem::replace(&mut self.locals, x.locals.clone()), std::mem::take(&mut self.splits), std::mem::take(&mut self.moved));
        let proof = self.by_call(tactic, &[], goal, 0);
        (*self.ctx, self.lets, self.locals, self.splits, self.moved) = outer;
        self.unfilled = open;
        proof
    }

    pub(super) fn same_relation(&self, x: E, y: E) -> bool {
        match (self.a.head_of(self.a.solved(x)), self.a.head_of(self.a.solved(y))) {
            (Global(i, _), Global(j, _)) => i == j,
            (x, y) => std::mem::discriminant(&x) == std::mem::discriminant(&y),
        }
    }

    /// Whether nothing can write this name.
    fn nameless(&self, name: SymId) -> bool { self.ast[name] == "_" || self.ast[name].starts_with('$') }

    /// Whether the variable with `depth - 1` others outside of it lost its name
    /// to a later one.
    pub(super) fn renamed(&self, depth: usize) -> bool {
        let Some(name) = self.ctx[depth - 1].0.filter(|name| !self.nameless(*name)) else { return false };
        self.ctx[depth..].iter().any(|c| c.0 == Some(name)) || self.visible(name).is_some_and(|id| self.lets[id].1 >= depth)
    }

    /// What can stand at a hole, what has no name after the others. If a tactic
    /// is the other choice, both are in one order. For a theorem the nearest comes first. In
    /// a function the proof is a part of the value, so there the oldest does,
    /// and what is added later changes nothing.
    fn known_names(&mut self, x: &Unfilled) -> Result<Vec<Known>> {
        let n = x.ctx.len();
        let kept = std::mem::replace(self.ctx, x.ctx.clone());
        let lets = std::mem::replace(&mut self.lets, x.lets.clone());
        let (mut found, mut unnamed) = (vec![], vec![]);
        for depth in (0..=n).rev() {
            for id in (0..x.lets.len()).rev() {
                let (Some(name), at, value, ty) = x.lets[id] else { continue };
                if at == depth && self.visible(name) == Some(id) { found.push((Some(name), value, ty, (n - depth) as u32)); }
            }
            if depth == 0 { break }
            if self.renamed(depth) { continue }
            let (name, ty) = x.ctx[depth - 1];
            let hidden = name.is_some_and(|name| self.ast[name].starts_with('$'));
            let name = name.filter(|name| !self.nameless(*name));
            if hidden && x.tactic.is_none() { continue }
            let by = (n - depth) as u32;
            let last = name.is_none() && x.tactic.is_none();
            (if last { &mut unnamed } else { &mut found }).push((name, self.a.put(Var(0))?, self.a.shift(ty, 1)?, by));
        }
        (*self.ctx, self.lets) = (kept, lets);
        if !x.proof { found.reverse(); unnamed.reverse(); }
        found.into_iter().chain(unnamed).map(|(name, value, ty, by)| {
            // What comes out of `∃ m, P(m)` has the type `(λ m => P(m))(m)`.
            let ty = self.a.shift(ty, by)?;
            Ok(Known { name, value: self.a.shift(value, by)?, ty: self.a.beta(ty)? })
        }).collect()
    }

    fn has_statement(&mut self, open: &[Unfilled]) -> Result<bool> {
        self.elsewhere(|el| {
            for x in open {
                *el.ctx = x.ctx.clone();
                if x.tactic.is_some() || el.is_statement(x)? { return Ok(true) }
            }
            Ok(false)
        })
    }

    /// Whether to look for a proof of this. A type that mentions no value, like
    /// `List(A)`, is that of data, and so is one that says less than what it
    /// contains, like `BitVec(8)` or `Array<Nat, 3>`. In a theorem `∃` is a
    /// proposition; in a function it holds an answer.
    pub(super) fn is_statement(&mut self, x: &Unfilled) -> Result<bool> {
        let ty = self.a.zonk(x.ty)?;
        Ok(self.says_something(ty)? && !self.holds_data_in(ty, x.proof, 0, &mut vec![], 0)?)
    }

    /// Whether a type of this context mentions a value.
    pub(super) fn says_something(&mut self, ty: E) -> Result<bool> {
        self.says_something_at(ty, 0)
    }

    fn says_something_at(&mut self, ty: E, initial: u32) -> Result<bool> {
        // `Void` is only a name for the empty type.
        if let Global(..) = self.a.get(ty) {
            let shape = self.a.whnf(self.module, ty, 0)?;
            if matches!(self.a.get(shape), Empty(_)) { return Ok(true) }
        }
        let mut todo = vec![(ty, initial)];
        let mut first = true;
        while let Some((x, depth)) = todo.pop() {
            self.a.tick(0)?;
            let node = self.a.get(x);
            match node {
                Sort(_) | Nat | Unit(_) => {}
                Var(i) if i < depth => {}
                Var(i) => {
                    let Some(entry) = self.ctx.len().checked_sub(1 + (i - depth) as usize).and_then(|at| self.ctx.get(at)) else { return Ok(false) };
                    if !first && !self.is_sort(entry.1)? { return Ok(true) }
                }
                Meta(m) => {
                    let of = self.a.meta_type(m);
                    if !first && !self.is_sort(of)? { return Ok(true) }
                }
                Global(id, ls) => {
                    let of = self.module.db.borrow().decl_type(id).map_err(|_| "unknown declaration")?;
                    let of = self.a.import(self.module, of, ls, 0)?;
                    if !self.is_sort(of)? { return Ok(true) }
                }
                Pi(..) | Sigma(..) | App(..) | Lam(..) | Squash(_) => {
                    node.map(|y, binds| { todo.push((y, depth + binds)); Ok(y) })?;
                }
                _ => return Ok(true),
            }
            first = false;
        }
        Ok(false)
    }

    /// Whether these are types, or functions to them.
    pub(super) fn is_sort(&mut self, mut ty: E) -> Result<bool> {
        loop {
            ty = self.a.solved(ty);
            match self.a.get(ty) {
                Sort(_) => return Ok(true),
                Pi(_, rest) => ty = rest,
                _ => return Ok(false),
            }
        }
    }

    /// Whether a value tells more than its type does.
    pub(super) fn holds_data(&mut self, ty: E, families: &mut Vec<u32>, d: usize) -> Result<bool> {
        self.holds_data_in(ty, false, 0, families, d)
    }

    fn holds_data_in(&mut self, ty: E, allow_exists: bool, depth: u32, families: &mut Vec<u32>, d: usize) -> Result<bool> {
        self.a.tick(d)?;
        let orders = self.orders();
        let ty = self.a.expose(self.module, ty, &|id| orders.contains(&id), d)?;
        let (head, args) = self.a.head_args(ty);
        Ok(match head {
            Id(..) | SEq(..) | Empty(_) | Unit(_) | Squash(_) | Meta(_) => false,
            Pi(_, rest) => self.holds_data_in(rest, allow_exists, depth + 1, families, d + 1)?,
            Var(_) => args.is_empty(),
            Global(id, _) if orders.contains(&id) => false,
            Global(id, _) if allow_exists && self.module.library("std::core::logic", "Exists") == Some(id) => false,
            Global(id, ls) => {
                let Some(f) = self.module.families.get(&id) else { return Ok(false) };
                if families.contains(&id) { return Ok(false) }
                if f.co { return Ok(true) }
                let is_or = self.module.library("std::core::logic", "Or") == Some(id);
                if f.constructor_count() > 1 && ((f.indices == 0 && !is_or) || !self.says_something_at(ty, depth)?) {
                    return Ok(true)
                }
                families.push(id);
                let res: Result<bool> = (|| {
                    for ctor in f.constructors() {
                        let mut rest = self.a.fields(self.module, ctor, ls, &args[..args.len().min(f.params.len())])?;
                        let mut data = vec![];
                        let mut field_depth = depth;
                        while let Pi(field, next) = self.a.get(rest) {
                            data.push(self.holds_data_in(field, allow_exists, field_depth, families, d + 1)?);
                            field_depth += 1;
                            rest = next;
                        }
                        // What the type mentions, it tells.
                        let n = data.len();
                        for (i, _) in data.into_iter().enumerate().filter(|x| x.1) {
                            if !self.a.depends_on(rest, (n - 1 - i) as u32, d)? { return Ok(true) }
                        }
                    }
                    Ok(false)
                })();
                families.pop();
                res?
            }
            _ => true,
        })
    }

    /// Whether the arguments of a call are only there to prove something.
    pub(super) fn proves(&mut self, id: u32) -> bool {
        if self.module.observations.contains_key(&id) || self.module.families.contains_key(&id) || self.module.built_by(id).is_some() {
            return self.proving
        }
        if matches!(self.module.definitions.get(id as usize), Some(Some(_))) { return false }
        // An opaque declaration whose result holds data (e.g. an axiom returning Nat, u8, Bool, or Type)
        // is not a theorem.
        let Ok(decl_ty) = self.module.db.borrow().decl_type(id) else { return true };
        let outer = self.a.aside();
        let data = self.a.import(self.module, decl_ty, 0, 0)
            .and_then(|ty| self.holds_data_in(ty, true, 0, &mut vec![], 0))
            .unwrap_or(false);
        self.a.end_aside(outer);
        !data
    }

    /// Whether what is left of a call's type ends in a type of data, like that
    /// of `K.inv(x, _)`.
    pub(super) fn gives_data(&mut self, Rest { mut rest, mut given }: Rest<'_>) -> bool {
        let mut binders = 1;
        loop {
            rest = self.a.solved(rest);
            match self.a.get(rest) {
                Pi(_, next) => (rest, binders) = (next, binders + 1),
                // One of the arguments before.
                Var(i) if i >= binders && let Some(&arg) = given.iter().rev().nth((i - binders) as usize) => (rest, given) = (arg, &[]),
                Nat | Sort(_) | Var(_) => return true,
                _ => return self.holds_data_in(rest, true, binders - 1, &mut vec![], 0).unwrap_or(false),
            }
        }
    }

    /// `K.half_pos` where `0 < half(x)` is expected: give a theorem the
    /// arguments that it still takes. Tells whether there were any.
    pub(super) fn with_rest(&mut self, i: Index, goal: E, (x, ty): (E, E), d: usize) -> Result<(E, E)> {
        if self.open_holes || !matches!(self.ast[i].kind, X::Path(_) | X::Generic(..) | X::Project(..) | X::Call(..)) { return Ok((x, ty)) }
        if !matches!(self.a.get(self.a.solved(ty)), Pi(..)) { return Ok((x, ty)) }
        if !self.leaves_out(x) { return Ok((x, ty)) }
        let written = self.a.solved(goal);
        if matches!(self.a.get(written), Pi(..)) { return Ok((x, ty)) }
        let shape = self.a.whnf(self.module, goal, d)?;
        if self.a.open_head(shape) { return Ok((x, ty)) }
        let goal = self.a.zonk(goal)?;
        if !self.says_something(goal)? || self.holds_data_in(goal, self.proving, 0, &mut vec![], 0)? { return Ok((x, ty)) }
        // A name can stand for a function too, so try that first.
        if matches!(self.a.get(shape), Pi(..)) && self.peeked(|el| Ok(el.equate(ty, goal).is_ok()))? { return Ok((x, ty)) }
        self.fill_rest(i, (x, ty), usize::MAX)
    }

    /// Whether this may stand for a call of it: `len` never means `len(_)`.
    pub(super) fn leaves_out(&self, x: E) -> bool {
        let Global(id, _) = self.a.head_of(x) else { return true };
        let m = self.module;
        !(m.families.contains_key(&id) || m.built_by(id).is_some()
            || !m.observations.contains_key(&id) && matches!(m.definitions.get(id as usize), Some(Some(_))))
    }

    /// Give a theorem the arguments that it still takes, to be found in scope.
    /// Of a function, `apply` leaves the first `most` for what comes below it.
    pub(super) fn fill_rest(&mut self, i: Index, (mut x, mut ty): (E, E), most: usize) -> Result<(E, E)> {
        ty = self.a.zonk(ty)?;
        let (head, given) = self.a.head_args(x);
        let tactics = if let Global(id, _) = head { self.module.defaults.get(&id) } else { None };
        let proof = self.leaves_out(x);
        let mut at = given.len();
        while at - given.len() < most && let Pi(dom, rest) = self.a.get(ty) {
            let hole = self.implicit(dom)?;
            let tactic = tactics.and_then(|ps| ps.get(at)).and_then(|p| p.tactic.as_deref()).map(Rc::from);
            at += 1;
            let is_proof = proof && !self.gives_data(rest.into());
            self.leave_open(i, dom, hole, is_proof, tactic);
            let name = self.label(head, at - 1);
            if let Some(left) = self.unfilled.last_mut().filter(|l| l.hole == hole) { left.name = name; }
            x = self.a.put(App(x, hole))?;
            let next = self.a.sub(rest, hole)?;
            ty = self.a.zonk(next)?;
        }
        Ok((x, ty))
    }

    /// Run this in another scope, and come back.
    fn elsewhere<T>(&mut self, f: impl FnOnce(&mut Self) -> T) -> T {
        let kept = (self.ctx.clone(), self.lets.clone());
        let found = f(self);
        (*self.ctx, self.lets) = kept;
        found
    }

    /// What is missing, for the first of these holes that is a statement.
    fn missing(&mut self, open: &[Unfilled], why: Option<(usize, String)>) -> Result<Box<Error>> {
        if let Some((i, why)) = why {
            let x = &open[i];
            (*self.ctx, self.lets) = (x.ctx.clone(), x.lets.clone());
            if let Some(e) = self.says_why(x)? { return Ok(e) }
            // Whoever proves this gives a proof without bars.
            let ty = if let Squash(claim) = self.a.get(self.a.solved(x.ty)) { claim } else { x.ty };
            let (ty, name) = (self.format_local(ty, x.ctx.len()), self.head_text(x.source));
            let tactic = x.tactic.as_deref().unwrap_or("");
            return Ok(tactics::err(format!("`{name}` needs `{ty}`. Nothing in scope proves it, nor does `by {tactic}`:\n{why}")).at(self.ast[x.source].span))
        }
        let mut first = None;
        let mut wanted = vec![];
        for (i, x) in open.iter().enumerate() {
            (*self.ctx, self.lets) = (x.ctx.clone(), x.lets.clone());
            if !self.is_statement(x)? { continue }
            first = first.or(Some(i));
            let text = self.format_local(x.ty, x.ctx.len());
            wanted.push(format!("`{}`", text));
        }
        let x = &open[first.unwrap_or(0)];
        (*self.ctx, self.lets) = (x.ctx.clone(), x.lets.clone());
        if let Some(e) = self.says_why(x)? { return Ok(e) }
        let span = self.ast[x.source].span;
        let written = matches!(self.ast[x.source].kind, X::Hole(_));
        if first.is_none() {
            // Hypotheses can say this, but they aren't tried.
            let ty = self.a.zonk(x.ty)?;
            let inside = self.a.whnf(self.module, ty, 0)?;
            if matches!(self.a.head_of(inside), Global(id, _) if self.module.library("std::core::logic", "Exists") == Some(id)) {
                let ty = self.format_local(ty, x.ctx.len());
                let who = if written { "`_`".to_owned() } else { format!("`{}`", self.head_text(x.source)) };
                return Ok(tactics::err(format!("{who} needs a proof of `{ty}`, and that contains an answer, so the value depends on which proof it is. Write it")).at(span))
            }
            if written { return Ok(self.hole(None, x.ty).at(span)) }
            let ty = self.format_local(x.ty, x.ctx.len());
            let name = self.head_text(x.source);
            return Ok(tactics::err(format!("nothing here says what one argument of `{name}` is, a `{ty}`. Write it out")).at(span))
        }
        // All that the call lacks, and not only what was looked at first.
        let source = x.source;
        if !written && open.len() < self.unfilled.iter().filter(|x| x.source == source).count() && let Some(e) = self.all_missing(source)? { return Ok(e) }
        let x = &open[first.unwrap_or(0)];
        (*self.ctx, self.lets) = (x.ctx.clone(), x.lets.clone());
        let who = if written { "`_`".to_owned() } else { format!("`{}`", self.head_text(x.source)) };
        let needs = if written { "stands for a proof of" } else { "needs" };
        let mut text = if let [one] = &wanted[..] {
            format!("{who} {needs} {one}, and nothing in scope proves it")
        } else {
            format!("{who} {needs} {}, and nothing in scope proves them together", wanted.join(" and "))
        };
        // What was about the same things.
        let goal = self.a.zonk(x.ty)?;
        let mut near = vec![];
        for k in self.known_names(x)? {
            let ty = self.a.zonk(k.ty)?;
            if !self.says_something(ty)? || !self.share_a_name(goal, ty)? { continue }
            near.push((!self.same_relation(ty, goal), near.len(), k));
        }
        near.sort_by_key(|k| (k.0, k.1));
        near.truncate(5);
        if !near.is_empty() { text += "\nin scope:"; }
        for (_, _, k) in near {
            let ty = self.format_local(k.ty, x.ctx.len());
            text += &format!("\n  {}: {ty}", k.name.map_or("_", |name| self.ast[name]));
        }
        Ok(tactics::err(text).at(span))
    }

    /// What a parameter such as `h: OrSay(P, why)` says itself.
    fn says_why(&mut self, x: &Unfilled) -> Result<Option<Box<Error>>> {
        let Some((_, why)) = self.or_say(x.ty)? else { return Ok(None) };
        let Some(text) = self.said(why) else { return Ok(None) };
        let name = self.head_text(x.source);
        let mut e = tactics::err("type mismatch");
        e.shown = Some(format!("`{name}` refuses this: {text}").into());
        Ok(Some(e.at(self.ast[x.source].span)))
    }

    /// Several proofs that one call lacks, if they have nothing to do with each
    /// other.
    fn all_missing(&mut self, source: Index) -> Result<Option<Box<Error>>> {
        let mut wanted = vec![];
        let mut alone = 0;
        for group in self.groups()? {
            let before = wanted.len();
            if !group.iter().any(|x| x.source == source) || matches!(self.fill(&group, false)?, Found::One) { continue }
            for x in group {
                (*self.ctx, self.lets) = (x.ctx.clone(), x.lets.clone());
                if !self.is_statement(&x)? { continue }
                let ty = self.format_local(x.ty, x.ctx.len());
                wanted.push(x.name.map_or(ty.clone(), |name| format!("{name}: {ty}")));
            }
            alone += usize::from(wanted.len() > before);
        }
        if alone < 2 { return Ok(None) }
        let text = format!("`{}` needs these, and nothing in scope proves them:\n  {}", self.head_text(source), wanted.join("\n  "));
        Ok(Some(tactics::err(text).at(self.ast[source].span)))
    }

    /// Whether two statements mention a variable for a value that both know.
    fn share_a_name(&mut self, x: E, y: E) -> Result<bool> {
        for i in 0..self.ctx.len() as u32 {
            let ty = self.ctx[self.ctx.len() - 1 - i as usize].1;
            if self.is_sort(ty)? || self.ctx[self.ctx.len() - 1 - i as usize].0.is_none() { continue }
            if let Global(id, _) = self.a.head_of(ty) && self.module.families.get(&id).is_some_and(|f| f.class) { continue }
            if self.a.depends_on(x, i, 0)? && self.a.depends_on(y, i, 0)? { return Ok(true) }
        }
        Ok(false)
    }

    fn both_fit(&mut self, x: &Unfilled, a: SymId, b: SymId) -> Box<Error> {
        let (a, b) = (self.ast[a], self.ast[b]);
        let what = if matches!(self.ast[x.source].kind, X::Hole(_)) { "`_`".to_owned() } else { format!("what `{}` leaves out", self.head_text(x.source)) };
        let why = if x.proof { "what follows depends on which it is" } else { "they say different things, which changes this value" };
        tactics::err(format!("both `{a}` and `{b}` fit {what}, and {why}. Write the one that you mean")).at(self.ast[x.source].span)
    }

    /// A callee as it is written.
    pub(super) fn head_text(&self, i: Index) -> String {
        match &self.ast[i].kind {
            X::Call(h, _) | X::Group(h) | X::Generic(h, ..) | X::Universes(h, _) | X::Unary(s::Unary::Explicit, h) => self.head_text(*h),
            X::Path(p) => p.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::"),
            X::Project(x, f) => format!("{}.{}", self.head_text(*x), self.ast[f.kind]),
            _ => "this".to_owned(),
        }
    }
}
