//! What a loop keeps, found where a proof needs it.
//!
//! In `while lo < hi { let m := (lo + hi) / 2; … xs[m] … }` nothing says that
//! `hi <= len(xs)`. If `omega` can't prove something in a function with a loop,
//! and only then, the function is read again with guesses: each variable that
//! the loop changes, against its value at the start, against the sides of the
//! tests in the loop, and against the names in those. What isn't true at the
//! start goes. The rest is assumed while the body is read, and what a round
//! doesn't keep then goes too, until nothing changes. In the end only those
//! are left that a proof used, and what keeps them.
//!
//! If that isn't enough, there is a second round with bounds that have the start
//! in them. `let mut i := from; while i < n { … }` keeps `i <= Nat::max(from, n)`,
//! since `from` can be larger than `n`.
//!
//! The state of such a loop is the library's `Loop::KeptState`, the variables with a
//! proof of the claims about them. So the claims go wherever the state goes:
//! `now.lo` still is a variable of the loop, and `omega` knows what is kept.
use super::*;
use loops::{Head, State};

const LOOP: &str = "std::core::loop";
const LOGIC: &str = "std::core::logic";
const NAT: &str = "std::num::nat";
/// The type of such a state. After it come its constructor and its fields.
const KEPT: &str = "Loop::KeptState";
const MAKE: u32 = 1;
const NOW: u32 = 2;
const PROOF: u32 = 3;
/// The declaration has to be read again, with fewer guesses.
pub(super) const AGAIN: &str = "what a loop keeps isn't settled yet";
/// How often a declaration is read at most.
const TRIES: usize = 24;
/// How many comparisons one loop starts with.
const GUESSES: usize = 120;
/// How many claims are proved although nothing in the loop needs them.
const FEW: usize = 4;

#[derive(Clone, Copy, PartialEq)]
enum Bound {
    /// The value of the variable before the loop.
    Start,
    /// This expression, where the loop begins.
    Side(Index),
    /// The same, or the start if that is farther: `Nat::max(from, n)`, or `Nat::min` for a
    /// bound from below. That is always true at the start.
    Farther(Index),
}

/// `x <= b`, `x < b`, `b <= x` or `b < x`.
#[derive(Clone, Copy, PartialEq)]
struct Guess { var: usize, bound: Bound, strict: bool, below: bool }

/// A guess about a loop.
type Claim = (s::StmtId, Guess);

/// What is guessed about the loops of a declaration, between its tries.
#[derive(Default)]
pub(super) struct Found {
    on: bool,
    /// Whether the bounds with the start in them are guessed too.
    farther: bool,
    loops: Vec<(s::StmtId, Vec<Guess>)>,
    /// The same with those that nothing used, if these were left out.
    all: Option<Vec<(s::StmtId, Vec<Guess>)>>,
    /// Only what isn't kept is left out from now on.
    settled: bool,
    /// The first tries, that find out what is needed. Nothing that they make
    /// stays. Each proves what it uses, and what the one before it `asked` for.
    searching: bool,
    asked: Vec<Claim>,
    /// What a round didn't keep in the first round of guesses. It isn't guessed again.
    wrong: Vec<Claim>,
    proved: Vec<Claim>,
    /// What the proofs of this try used, which claims each claim needs to be
    /// kept, and which a round doesn't keep.
    used: Vec<Claim>,
    needs: Vec<(Claim, Claim)>,
    lost: Vec<Claim>,
    /// A claim that a proof used and that a round doesn't keep, in words. One about
    /// a bound says more than one about where the variable starts, which is `true` here.
    near: Option<(bool, String)>,
    /// How many loops with guesses are around the place that is read.
    open: usize,
}

/// The claims about the state of one loop, from outside of it.
pub(super) struct Keeping {
    stmt: s::StmtId,
    guesses: Vec<Guess>,
    /// The type of the variables, and the claims as a function of them.
    plain: E,
    family: E,
    /// `Loop::KeptState` of both.
    pub ty: E,
    /// Each claim as a function of the single variables.
    claims: Vec<E>,
    /// How many entries are around the loop.
    outer: usize,
}

/// The state after a loop that kept something, and its type around the loop,
/// where the context is this.
pub(super) struct After { ctx: Vec<E>, state: E, ty: E, stmt: s::StmtId, guesses: Vec<Guess>, name: Option<SymId> }

/// What stands for such a state in a message. Its part `lo` is just `lo`.
pub(super) const RESULT: &str = "$after";

/// Where the context has the proof of what a loop keeps.
#[derive(Clone)]
pub(super) struct Known { at: usize, stmt: s::StmtId, guesses: Vec<Guess> }

impl Module {
    /// Try again with what the loops in a function may keep.
    #[cold]
    pub(super) fn retry_kept(
        &mut self, ast: &s::Ast<'_>, root: s::DeclId,
        accept: &mut impl FnMut(Checked), scratch: &mut Scratch, original: Box<Error>,
    ) -> Result<()> {
        let unproved = |e: &Error| ["counterexample to ", "omega: unproved"].iter().any(|t| e.message.contains(t));
        if self.kept.borrow().on || original.resource || !unproved(&original) || !has_loop(ast, root)
            || self.library(LOOP, KEPT).is_none() { return Err(original) }
        let _phase = trace::phase_of("elab", "retry_kept");
        let mut result = Err(original);
        // The editor shows the last try, and nothing of what was only guessed.
        let (noted, span) = (self.info.get_mut().clone(), ast[root].span);
        let around: Vec<_> = noted.iter().filter(|i| i.span.start < span.start || span.end < i.span.end).cloned().collect();
        let mut shown = noted;
        for farther in [false, true] {
            let (near, wrong) = (self.kept.get_mut().near.take(), std::mem::take(&mut self.kept.get_mut().wrong));
            *self.kept.get_mut() = Found { on: true, farther, searching: true, near, wrong, ..Found::default() };
            let mut over = false;
            for _ in 0..TRIES {
                let found = self.kept.get_mut();
                if !found.loops.is_empty() && found.loops.iter().all(|l| l.1.is_empty()) {
                    // Without any claim it fails as it did.
                    let Some(all) = found.all.take() else { break };
                    (found.loops, found.settled) = (all, true);
                }
                (found.used, found.needs, found.lost, found.proved, found.open) = (vec![], vec![], vec![], vec![], 0);
                self.info.get_mut().clone_from(&around);
                let found = self.item(ast, root, accept, scratch)
                    .or_else(|e| if e.message == AGAIN { Err(e) } else { self.retry_tactics(ast, root, accept, scratch, e) });
                match found {
                    Ok(()) => { (result, over) = (Ok(()), true); shown.clone_from(self.info.get_mut()); break }
                    Err(e) if e.message == AGAIN => {}
                    Err(e) if e.wants_more() => { (result, over) = (Err(e), true); break }
                    Err(e) => {
                        let found = self.kept.get_mut();
                        let behind = found.open == 0 && found.loops.iter().any(|l| !l.1.is_empty());
                        let about = !unproved(&e) && !e.resource;
                        if about && std::mem::take(&mut found.searching) {
                            // Something else is wrong. Only what is proved can be shown there.
                            found.leave_out(false);
                            found.settled = true;
                            continue
                        }
                        found.wrong.extend(&found.lost);
                        // The first error is solved if this one is after the loop, or about something else.
                        if behind || about { result = Err(e); }
                        if !behind && found.leave_out(false) { continue }
                        // A proof can fail without something that it didn't use.
                        let Some(all) = found.all.take() else {
                            if about { shown.clone_from(self.info.get_mut()); over = true; }
                            break
                        };
                        (found.loops, found.settled) = (all, true);
                    }
                }
            }
            if over { break }
        }
        *self.info.get_mut() = shown;
        if let (Err(e), Some((_, claim))) = (&mut result, self.kept.get_mut().near.take()) && unproved(e) {
            let more = format!("\nIt would follow if each round of the loop kept `{claim}`, which is true at the start");
            if let Some(shown) = &mut e.shown { *shown = format!("{shown}{more}").into() }
            e.message += &more;
        }
        // With a hole in it, `explain` reads it once more, and what was found holds there.
        if result.as_ref().is_err_and(|e| e.is_from_hole()) { self.kept.get_mut().settled = true } else { self.forget_kept() }
        result
    }

    pub(super) fn forget_kept(&mut self) { if self.kept.get_mut().on { *self.kept.get_mut() = Found::default() } }
}

/// Whether this is a function with a loop in its body.
fn has_loop(ast: &s::Ast<'_>, root: s::DeclId) -> bool {
    let Item::Fn(_, _, body) = &ast[root].kind.item else { return false };
    condition::statements(ast, vec![*body]).into_iter().any(|id| condition::is_loop(ast, id))
}

/// `i`, if this is `i` or `i.to_nat()`.
fn alone(ast: &s::Ast<'_>, mut i: Index) -> Option<SymId> {
    loop {
        match &ast[i].kind {
            X::Path(path) => return if let [name] = path.as_slice() { Some(name.kind) } else { None },
            X::Group(x) => i = *x,
            X::Call(f, args) if args.is_empty() => i = *f,
            X::Project(x, f) if ast[f.kind] == "to_nat" => i = *x,
            _ => return None,
        }
    }
}

/// The variables that a test compares with something, and whether they are
/// below it: `i` and `n` for `i < n`.
fn meets(ast: &s::Ast<'_>, test: Index, out: &mut Vec<(SymId, Index, bool)>) {
    let mut todo = vec![test];
    while let Some(i) = todo.pop() {
        match ast[i].kind {
            X::Group(x) | X::Unary(_, x) => todo.push(x),
            X::Binary(op @ (Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge | Binary::Ne), a, b) => {
                let (up, down) = (matches!(op, Binary::Lt | Binary::Le | Binary::Ne), matches!(op, Binary::Gt | Binary::Ge | Binary::Ne));
                for (x, other, up, down) in [(a, b, up, down), (b, a, down, up)] {
                    let Some(name) = alone(ast, x) else { continue };
                    if up { out.push((name, other, true)) }
                    if down { out.push((name, other, false)) }
                }
            }
            X::Binary(_, a, b) => todo.extend([b, a]),
            _ => {}
        }
    }
}

/// What a test compares, and the names in that.
fn sides(ast: &s::Ast<'_>, test: Index, out: &mut Vec<Index>) {
    let mut todo = vec![test];
    while let Some(i) = todo.pop() {
        match ast[i].kind {
            X::Group(x) | X::Unary(_, x) => todo.push(x),
            X::Binary(Binary::Lt | Binary::Le | Binary::Gt | Binary::Ge | Binary::Eq | Binary::Ne, a, b) => {
                let (mut inside, mut stmts) = (vec![b, a], vec![]);
                while let Some(i) = inside.pop() {
                    if [a, b].contains(&i) || matches!(ast[i].kind, X::Path(_)) { out.push(i) }
                    condition::parts(ast, i, &mut inside, &mut stmts);
                }
            }
            X::Binary(_, a, b) => todo.extend([b, a]),
            _ => {}
        }
    }
}

impl Found {
    /// Whether a claim that isn't kept is better than the one found for the message.
    fn tells_more(&self, start: bool) -> bool { self.near.as_ref().is_none_or(|near| near.0 && !start) }

    fn guesses(&mut self, stmt: s::StmtId) -> Option<&mut Vec<Guess>> { self.loops.iter_mut().find(|l| l.0 == stmt).map(|l| &mut l.1) }

    /// Leave out what isn't kept, and after the whole declaration also what
    /// nothing used. Whether to read the declaration again.
    fn leave_out(&mut self, whole: bool) -> bool {
        let before = self.loops.clone();
        self.wrong.extend(&self.lost);
        self.used.retain(|x| !self.lost.contains(x));
        for (stmt, guesses) in &mut self.loops { guesses.retain(|&g| !self.lost.contains(&(*stmt, g))) }
        if !whole || self.settled { return self.loops != before }
        let (wanted, all) = (self.wanted(), self.loops.clone());
        if self.searching {
            // What was used after its loop hasn't been proved.
            let more = wanted.iter().any(|x| !self.proved.contains(x));
            self.asked.clone_from(&wanted);
            if more { return true }
        }
        for (stmt, guesses) in &mut self.loops { guesses.retain(|&g| wanted.contains(&(*stmt, g))) }
        if self.loops != all { self.all = Some(all) }
        std::mem::take(&mut self.searching) || self.loops != before
    }

    /// The claims that something uses, or that keep one that is used.
    fn wanted(&self) -> Vec<Claim> {
        let mut found = self.used.clone();
        let mut i = 0;
        while let Some(&x) = found.get(i) {
            for &(a, b) in &self.needs { if a == x && !found.contains(&b) { found.push(b) } }
            i += 1;
        }
        found
    }
}

impl Elab<'_, '_> {
    /// Leave out what nothing needed, once a declaration is read to its end.
    /// With `holes` in it, all that is kept could be of use there.
    pub(super) fn settle_kept(&mut self, holes: bool) -> Result<()> {
        let found = &mut *self.module.kept.borrow_mut();
        if !found.on { return Ok(()) }
        if holes { for (stmt, guesses) in &found.loops { found.used.extend(guesses.iter().map(|&g| (*stmt, g))) } }
        if !found.leave_out(true) { return Ok(()) }
        let mut e = Box::<Error>::from(AGAIN);
        e.resource = true;
        Err(e)
    }

    /// The comparisons to begin with, for the variables with these names.
    fn guesses(&self, stmt: s::StmtId, head: Head, body: Index, names: &[Option<SymId>]) -> Vec<Guess> {
        let (mut tests, mut bounds) = (vec![], vec![]);
        match (head, &self.ast[stmt].kind) {
            (Head::While(cond, _), _) => tests.push(cond),
            (_, &s::Stmt::For { iter, .. }) => bounds.push(iter),
            _ => {}
        }
        let (mut todo, mut stmts) = (vec![body], vec![]);
        while let Some(i) = todo.pop() {
            if let X::If { cond, .. } = self.ast[i].kind { tests.push(cond) }
            condition::parts(self.ast, i, &mut todo, &mut stmts);
        }
        let mut met = vec![];
        for test in tests {
            sides(self.ast, test, &mut bounds);
            if self.module.kept.borrow().farther { meets(self.ast, test, &mut met) }
        }
        let mut out = vec![];
        for (var, name) in names.iter().enumerate() {
            for bound in std::iter::once(Bound::Start).chain(bounds.iter().map(|&i| Bound::Side(i))) {
                for (below, strict) in [(true, false), (true, true), (false, false), (false, true)] { out.push(Guess { var, bound, strict, below }) }
            }
            // A variable that moves until it meets the bound of its test.
            for &(own, i, below) in &met { if Some(own) == *name { out.push(Guess { var, bound: Bound::Farther(i), strict: false, below }) } }
        }
        out
    }

    /// What a guess says. `input` are the variables in the loop, the last
    /// entries in scope, and `slots` those before it.
    fn guessed_claim(&mut self, g: Guess, input: &[usize], slots: &[usize], d: usize) -> Result<E> {
        let (x, ty) = self.read_slot(input[g.var])?;
        let (b, of) = match g.bound {
            Bound::Start => (self.read_slot(slots[g.var])?.0, ty),
            Bound::Side(i) | Bound::Farther(i) if self.only_numbers(i) => (self.check(i, ty, d)?, ty),
            Bound::Side(i) | Bound::Farther(i) => self.infer(i, d)?,
        };
        self.resolve_known()?;
        let (b, of) = (self.a.zonk(b)?, self.a.zonk(of)?);
        ensure(!self.a.depends_on(b, (input.len() - 1 - g.var) as u32, 0)?, "this compares a variable with itself")?;
        let farther = matches!(g.bound, Bound::Farther(_));
        let start = if farther { let start = self.read_slot(slots[g.var])?.0; self.a.zonk(start)? } else { x };
        let mut sides = [(x, ty), (b, of), (start, ty)];
        let (same, numbers) = (self.tried(|el| el.equate(ty, of))?.is_ok(), [self.is_nat(ty, d)?, self.is_nat(of, d)?]);
        ensure(same || numbers.contains(&true), "these are words of different widths")?;
        for (s, number) in sides.iter_mut().zip([numbers[0], numbers[1], numbers[0]]) {
            if number { continue }
            // Only what has a position is a number for `omega`.
            let n = self.operator_at("Position", "position", s.1, &[s.0], d)?.ok_or("this isn't a number")?;
            if !same || farther { *s = (n, E::NAT) }
        }
        if farther {
            ensure(g.below || !self.is_literal_zero(start) && !self.is_literal_zero(b), "this is always true")?;
            for i in 0..input.len() { ensure(!self.a.depends_on(b, i as u32, 0)?, "this bound moves too")?; }
            let id = self.module.library(NAT, if g.below { "Nat::max" } else { "Nat::min" }).ok_or("`Nat::max` isn't there")?;
            let f = self.a.put(Global(id, 0))?;
            sides[1] = (self.a.apply(f, &[sides[2].0, sides[1].0])?, E::NAT);
        }
        let carrier = if self.is_nat(sides[0].1, d)? { E::NAT } else { sides[0].1 };
        let [low, high] = if g.below { [sides[0].0, sides[1].0] } else { [sides[1].0, sides[0].0] };
        ensure(g.strict || !self.is_literal_zero(low), "this is always true")?;
        let claim = if carrier == E::NAT {
            let ops = self.module.operations().ok_or(omega::MISSING_ARITHMETIC)?;
            let op = self.a.put(Global(ops[if g.strict { 3 } else { 2 }], 0))?;
            self.a.apply(op, &[low, high])?
        } else {
            let (class, method) = operators::meaning(if g.strict { "<" } else { "<=" }).ok_or("no order")?;
            self.operator_at(class, method, carrier, &[low, high], d)?.ok_or("no order")?
        };
        let claim = self.a.zonk(claim)?;
        ensure(self.a.unsolved(claim)? == 0, "a part of this isn't known")?;
        Ok(claim)
    }

    /// The number that this is written as, also as a word.
    fn literal_in(&self, x: E) -> Option<solve::Node> {
        match self.a.head_args(x) {
            (n @ (Zero | Lit(_) | Big(_)), args) if args.is_empty() => Some(n),
            (Global(id, _), args) if self.module.library("std::data::bitvec::core", "BitVec::of_nat") == Some(id) => self.literal_in(*args.last()?),
            _ => None,
        }
    }

    fn is_literal(&self, x: E) -> bool { self.literal_in(x).is_some() }

    fn is_literal_zero(&self, x: E) -> bool { matches!(self.literal_in(x), Some(Zero | Lit(0))) }

    /// What this loop may keep, and the proof that it is true at the start.
    pub(super) fn keeping(&mut self, stmt: s::StmtId, head: Head, body: Index, slots: &[usize], plain: E, d: usize) -> Result<Option<(Keeping, E)>> {
        if !self.module.kept.borrow().on || slots.is_empty() { return Ok(None) }
        let guesses = self.module.kept.borrow_mut().guesses(stmt).cloned();
        let guesses = guesses.unwrap_or_else(|| self.guesses(stmt, head, body, &slots.iter().map(|&i| self.lets[i].0).collect::<Vec<_>>()));
        let (outer, lets, starts) = (self.ctx.len(), self.lets.len(), self.starts.len());
        let mut state = State { slots: vec![], ty: plain, kept: None };
        let mut values = vec![];
        for &i in slots {
            let (x, ty) = self.read_slot(i)?;
            state.slots.push((self.lets[i].0.unwrap(), ty));
            values.push(self.a.zonk(x)?);
        }
        let input = self.enter(&state, outer)?;
        let mut claims: Vec<(Guess, E)> = vec![];
        for g in guesses {
            if claims.len() == GUESSES { break }
            let before = self.module.kept.borrow().used.len();
            let claim = self.tried(|el| el.guessed_claim(g, &input, slots, d))?;
            // `a[j] <= x` has a proof in it, which can use other claims.
            let used = self.module.kept.borrow_mut().used.split_off(before);
            let mut claim = match claim {
                Err(e) if e.wants_more() => return Err(e),
                Err(_) => continue,
                Ok(claim) => claim,
            };
            self.module.kept.borrow_mut().needs.extend(used.into_iter().map(|x| ((stmt, g), x)));
            for k in (outer..self.ctx.len()).rev() { claim = self.a.put(Lam(self.ctx[k].1, claim))? }
            let mut there = false;
            for &(_, other) in &claims { there |= self.a.alike(claim, other)? }
            if !there { claims.push((g, claim)) }
        }
        // Only now, so that the same claim in another form isn't tried either.
        claims.retain(|&(g, _)| !self.module.kept.borrow().wrong.contains(&(stmt, g)));
        self.ctx.truncate(outer);
        self.lets.truncate(lets);
        self.starts.truncate(starts);
        let mut k = Keeping { stmt, guesses: vec![], plain, family: E::NAT, ty: E::NAT, claims: vec![], outer };
        let (mut start, mut missed) = (vec![], None);
        self.one_try = true;
        for (g, claim) in claims {
            // `Nat::max(from, n)` is only of use if `i <= n` isn't true.
            if let Bound::Farther(i) = g.bound && k.guesses.contains(&Guess { bound: Bound::Side(i), ..g }) { continue }
            // `x < b` isn't true if `x <= b` isn't.
            if g.strict && missed == Some(Guess { strict: false, ..g }) { continue }
            let goal = self.a.apply(claim, &values)?;
            let goal = self.a.beta(goal)?;
            let proof = self.kept_proof((stmt, g), goal, d).inspect_err(|_| self.one_try = false)?;
            if let Some(proof) = proof {
                k.guesses.push(g);
                k.claims.push(claim);
                start.push((proof, goal));
            } else { missed = Some(g) }
        }
        self.one_try = false;
        let last = { let found = self.module.kept.borrow(); !found.searching && !found.settled };
        if last && k.guesses.len() > 1 { self.leave_out_implied(&mut k, &mut start, &state, d)?; }
        {
            let mut found = self.module.kept.borrow_mut();
            if let Some(old) = found.guesses(stmt) { old.clone_from(&k.guesses) } else { found.loops.push((stmt, k.guesses.clone())) }
        }
        if k.guesses.is_empty() { return Ok(None) }
        self.enter(&state, outer)?;
        let vars = (0..slots.len()).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
        let claims = self.claims_for(&k, &vars)?;
        let whole = self.joined_claims(&claims)?;
        self.ctx.truncate(outer);
        self.lets.truncate(lets);
        self.starts.truncate(starts);
        let whole = self.on_state(&state, 0, whole)?;
        k.family = self.a.put(Lam(plain, whole))?;
        let level = self.carrier_level(plain, d)?;
        let (sort, claims) = (self.a.put(Sort(level))?, self.a.put(Sort(0))?);
        let family_ty = self.a.put(Pi(plain, claims))?;
        k.ty = self.library_call(LOOP, KEPT, &[(plain, sort), (k.family, family_ty)], true)?.0;
        Ok(Some((k, self.joined_proofs(&start)?.0)))
    }

    /// `0 < i` says nothing beside `2 <= i`. Of claims that follow from each other
    /// the first one stays.
    fn leave_out_implied(&mut self, k: &mut Keeping, start: &mut Vec<(E, E)>, state: &State, d: usize) -> Result<()> {
        let (lets, starts, all) = (self.lets.len(), self.starts.len(), k.guesses.clone());
        self.enter(state, k.outer)?;
        let vars = (0..state.slots.len()).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
        let mut claims = self.claims_for(k, &vars)?;
        for i in (0..claims.len()).rev() {
            if claims.len() == 1 { break }
            let claim = claims.remove(i);
            let others = self.joined_claims(&claims)?;
            self.ctx.push((None, others));
            let goal = self.a.shift(claim, 1)?;
            let used = self.module.kept.borrow().used.len();
            let proof = self.tried(|el| el.by_call("omega", &[], goal, d));
            self.module.kept.borrow_mut().used.truncate(used);
            self.ctx.pop();
            match proof? {
                Ok(_) => { k.guesses.remove(i); k.claims.remove(i); start.remove(i); }
                Err(e) if e.wants_more() => return Err(e),
                Err(_) => claims.insert(i, claim),
            }
        }
        self.ctx.truncate(k.outer);
        self.lets.truncate(lets);
        self.starts.truncate(starts);
        if k.guesses.len() < all.len() {
            // A proof could still need one of them as it is.
            let found = &mut *self.module.kept.borrow_mut();
            let before = found.loops.clone();
            let with = found.all.get_or_insert(before).iter_mut().find(|l| l.0 == k.stmt);
            if let Some((_, guesses)) = with && !all.iter().all(|g| guesses.contains(g)) { *guesses = all; }
        }
        Ok(())
    }

    /// Prove a claim for a state, and remember which other claims that uses.
    fn kept_proof(&mut self, claim: Claim, goal: E, d: usize) -> Result<Option<E>> {
        let before = self.module.kept.borrow().used.len();
        let outer = std::mem::replace(&mut self.guessing_kept, true);
        let proof = self.tried(|el| el.by_call("omega", &[], goal, d));
        self.guessing_kept = outer;
        let proof = proof?;
        let found = &mut *self.module.kept.borrow_mut();
        let used = found.used.split_off(before);
        match proof {
            Ok(proof) => { found.needs.extend(used.into_iter().map(|x| (claim, x))); Ok(Some(proof)) }
            Err(e) if e.wants_more() => Err(e),
            Err(_) => Ok(None),
        }
    }

    /// `P ∧ (Q ∧ R)`
    fn joined_claims(&mut self, claims: &[E]) -> Result<E> {
        let sort = self.a.put(Sort(0))?;
        let (&last, rest) = claims.split_last().ok_or("nothing is kept")?;
        let mut whole = last;
        for &claim in rest.iter().rev() { whole = self.known_call(LOGIC, "And", &[(claim, sort), (whole, sort)])?.0 }
        Ok(whole)
    }

    fn joined_proofs(&mut self, proofs: &[(E, E)]) -> Result<(E, E)> {
        let (&last, rest) = proofs.split_last().ok_or("nothing is kept")?;
        let mut whole = last;
        for &proof in rest.iter().rev() { whole = self.known_call(LOGIC, "And::mk", &[proof, whole])? }
        Ok(whole)
    }

    /// The claims for these values here, which can be inside of the loop.
    fn claims_for(&mut self, k: &Keeping, values: &[E]) -> Result<Vec<E>> {
        let by = (self.ctx.len() - k.outer) as u32;
        k.claims.iter().map(|&claim| {
            let claim = self.a.shift(claim, by)?;
            let claim = self.a.apply(claim, values)?;
            self.a.beta(claim)
        }).collect()
    }

    /// The proof of the claims is the next entry in scope, for these variables.
    pub(super) fn enter_kept(&mut self, k: &Keeping, vars: &[E]) -> Result<()> {
        let claims = self.claims_for(k, vars)?;
        let claim = self.joined_claims(&claims)?;
        self.kept_at.push(Known { at: self.ctx.len(), stmt: k.stmt, guesses: k.guesses.clone() });
        self.module.kept.borrow_mut().open = self.kept_at.len();
        self.ctx.push((None, claim));
        Ok(())
    }

    /// After a loop, with this many of those entries before it.
    pub(super) fn leave_kept(&mut self, around: usize) {
        self.kept_at.truncate(around);
        self.module.kept.borrow_mut().open = around;
    }

    /// The constructor or a field of this state, where `by` entries are new.
    fn kept_part(&mut self, k: &Keeping, at: u32, more: &[E], by: u32) -> Result<E> {
        let Global(id, levels) = self.a.head_of(k.ty) else { return Err("the state of a loop has another type".into()) };
        let f = self.a.put(Global(id + at, levels))?;
        let mut args = vec![self.a.shift(k.plain, by)?, self.a.shift(k.family, by)?];
        args.extend(more);
        self.a.apply(f, &args)
    }

    /// A state, here.
    pub(super) fn kept_state(&mut self, k: &Keeping, now: E, proof: E) -> Result<E> {
        let by = (self.ctx.len() - k.outer) as u32;
        self.kept_part(k, MAKE, &[now, proof], by)
    }

    /// The variables in a state, with their type, and the proof about them.
    pub(super) fn parts_of_kept(&mut self, k: &Keeping, state: E, by: u32) -> Result<((E, E), E)> {
        let now = self.kept_part(k, NOW, &[state], by)?;
        Ok(((now, self.a.shift(k.plain, by)?), self.kept_part(k, PROOF, &[state], by)?))
    }

    /// The next state and its type, from its variables in `slots`. If a round doesn't keep
    /// something, this goes on to see what else isn't kept, and then the
    /// declaration is read again without it.
    pub(super) fn next_kept(&mut self, k: &Keeping, slots: &[usize], now: E, d: usize) -> Result<(E, E)> {
        let mut values = vec![];
        for &i in slots { values.push(self.read_slot(i)?.0) }
        let goals = self.claims_for(k, &values)?;
        let proof = if self.module.kept.borrow().searching { self.search_kept(k, &goals, d)?; E::NAT } else {
            let all: Vec<_> = (0..goals.len()).collect();
            self.keep_some(k, &goals, &all, d)?
        };
        let ty = self.a.shift(k.ty, (self.ctx.len() - k.outer) as u32)?;
        Ok((self.kept_state(k, now, proof)?, ty))
    }

    /// Prove the claims that something used, and those that their proofs use.
    /// If one isn't kept, those that used it need another proof.
    fn search_kept(&mut self, k: &Keeping, goals: &[E], d: usize) -> Result<()> {
        let mut done = vec![false; goals.len()];
        loop {
            let (mut left, mut open) = (vec![], vec![]);
            {
                let found = &mut *self.module.kept.borrow_mut();
                for (i, &g) in k.guesses.iter().enumerate() {
                    let claim = (k.stmt, g);
                    if found.lost.contains(&claim) { continue }
                    left.push(i);
                    // What another loop doesn't keep is only gone in the next try.
                    let again = found.needs.iter().any(|(a, b)| *a == claim && b.0 == k.stmt && found.lost.contains(b));
                    if again || !done[i] && (found.used.contains(&claim) || found.asked.contains(&claim) || found.needs.iter().any(|(_, b)| *b == claim)) { open.push(i) }
                }
                found.needs.retain(|(a, b)| b.0 != k.stmt || !open.iter().any(|&i| *a == (k.stmt, k.guesses[i])));
            }
            // What comes after the loop used something that isn't kept. So it has to know which of
            // the others are, if they are few.
            let missed = { let found = self.module.kept.borrow(); found.asked.iter().any(|x| x.0 == k.stmt && found.lost.contains(x)) };
            let more: Vec<_> = left.iter().copied().filter(|&i| !done[i]).collect();
            if open.is_empty() && missed && more.len() <= FEW { open = more; }
            if open.is_empty() {
                self.nearly_kept(k)?;
                let proved = left.into_iter().filter(|&i| done[i]).map(|i| (k.stmt, k.guesses[i]));
                self.module.kept.borrow_mut().proved.extend(proved);
                return Ok(())
            }
            for &i in &open { done[i] = true; }
            if left.len() == goals.len() {
                self.keep_some(k, goals, &open, d)?;
                continue
            }
            // In place of the claims before the round come those that are left.
            let (place, claims) = self.claims_before(k)?;
            let (at, depth) = (self.kept_at[place].at, self.ctx.len());
            let claims: Vec<_> = left.iter().map(|&i| claims[i]).collect();
            let claim = self.joined_claims(&claims)?;
            let known = Known { at: depth, stmt: k.stmt, guesses: left.iter().map(|&i| k.guesses[i]).collect() };
            let before = (self.unread.replace(at), std::mem::replace(&mut self.kept_at[place], known));
            self.ctx.push((None, claim));
            let result = goals.iter().map(|&x| self.a.shift(x, 1)).collect::<Result<Vec<_>>>().and_then(|goals| self.keep_some(k, &goals, &open, d));
            self.ctx.truncate(depth);
            (self.unread, self.kept_at[place]) = before;
            result?;
        }
    }

    /// Which of the entries is for this loop, and the claims before its round.
    fn claims_before(&mut self, k: &Keeping) -> Result<(usize, Vec<E>)> {
        let place = self.kept_at.iter().rposition(|x| x.stmt == k.stmt).ok_or("this isn't in the loop")?;
        let (by, n) = (self.ctx.len() - self.kept_at[place].at, self.a.head_arity(k.claims[0]));
        let vars = (0..n).map(|i| self.a.put(Var((by + n - 1 - i) as u32))).collect::<Result<Vec<_>>>()?;
        Ok((place, self.claims_for(k, &vars)?))
    }

    /// Remember a claim that a proof used and that a round doesn't keep.
    fn nearly_kept(&mut self, k: &Keeping) -> Result<()> {
        for i in 0..k.guesses.len() {
            let (of, start) = ((k.stmt, k.guesses[i]), k.guesses[i].bound == Bound::Start);
            {
                let found = self.module.kept.borrow();
                if !found.lost.contains(&of) || !found.used.contains(&of) || !found.tells_more(start) { continue }
            }
            let claim = self.claims_before(k)?.1[i];
            if self.says_little(of.1, claim) { continue }
            let text = self.format_local(claim, self.ctx.len());
            self.module.kept.borrow_mut().near = Some((start, text));
        }
        Ok(())
    }

    /// Prove these of the claims, together.
    fn keep_some(&mut self, k: &Keeping, goals: &[E], which: &[usize], d: usize) -> Result<E> {
        let sizes = (self.ctx.len(), self.lets.len(), self.facts.len());
        let goals: Vec<_> = which.iter().map(|&i| goals[i]).collect();
        let goal = self.joined_claims(&goals)?;
        let of: Vec<_> = which.iter().map(|&i| (k.stmt, k.guesses[i])).collect();
        let proof = self.keep(&of, goal, 6, d);
        self.ctx.truncate(sizes.0);
        self.lets.truncate(sizes.1);
        self.facts.truncate(sizes.2);
        proof
    }

    /// Prove what a round keeps, all together. So each `if` that the next state
    /// depends on is taken apart once, as [Self::decrease] does for one goal.
    fn keep(&mut self, of: &[Claim], goal: E, splits: usize, d: usize) -> Result<E> {
        self.a.tick(d)?;
        let goal = self.a.zonk(goal)?;
        if let Some(c) = if splits == 0 { None } else { self.choice_in(goal)? } {
            return self.chosen_in(&c, goal, None, &mut |el, _, goal| el.keep(of, goal, splits - 1, d + 1), d)
        }
        let (mut proofs, mut rest) = (vec![], goal);
        for (i, &claim) in of.iter().enumerate() {
            let mut one = rest;
            if i + 1 < of.len() {
                let [first, more] = self.a.head_args(rest).1[..] else { return Err("expected what a loop keeps".into()) };
                (one, rest) = (first, more);
            }
            let mut proof = None;
            if !self.module.kept.borrow().lost.contains(&claim) {
                proof = self.kept_proof(claim, one, d)?;
                if proof.is_none() { self.module.kept.borrow_mut().lost.push(claim) }
            }
            // Without a proof, the declaration is read again before anyone looks at this.
            proofs.push((proof.unwrap_or(E::NAT), one));
        }
        Ok(self.joined_proofs(&proofs)?.0)
    }

    /// The variables after the loop. What it kept is still true for them.
    pub(super) fn after_loop(&mut self, k: &Keeping, slots: &[(SymId, E)], state: E) -> Result<E> {
        let (now, _) = self.parts_of_kept(k, state, 0)?;
        let name = if let [(name, _)] = slots { Some(*name) } else { None };
        self.after.push(After { ctx: self.ctx.iter().map(|x| x.1).collect(), state, ty: k.ty, stmt: k.stmt, guesses: k.guesses.clone(), name });
        Ok(now.0)
    }

    /// What is true because a loop kept it, about each state in scope and each
    /// one that the goal or a fact mentions, as `f::loop(n).run(start).i`.
    pub(super) fn kept_facts(&mut self, goal: E) -> Result<Vec<(E, E)>> {
        let (mut out, n) = (self.while_end_facts(self.ctx.len())?, self.ctx.len());
        if self.module.library(LOOP, KEPT).is_none() { return Ok(out) }
        let (mut todo, mut seen) = (vec![self.a.zonk(goal)?], heather_k1::hash::HashSet::default());
        for i in 0..n {
            let ty = self.a.shift(self.ctx[i].1, (n - i) as u32)?;
            let Some(state) = self.a.kept_state_type(self.module, ty) else { todo.push(self.a.zonk(ty)?); continue };
            let x = self.a.put(Var((n - 1 - i) as u32))?;
            out.push(self.kept_fact(x, state)?);
        }
        while let Some(x) = todo.pop() {
            self.a.tick(0)?;
            // Under a binder a state can depend on its variable.
            if !seen.insert(x) || matches!(self.a.get(x), Lam(..) | Pi(..) | Sigma(..)) { continue }
            if let (Global(id, levels), args) = self.a.head_args(x) && let [plain, family, state] = args[..]
                && let Some(&(of, _)) = self.module.observations.get(&id) && id == of + NOW && self.module.families[&of].owner == KEPT
                && !matches!(self.a.get(state), Var(_))
            {
                out.push(self.kept_fact(state, KeptType { id: of, levels, plain, family })?);
                continue
            }
            todo.extend(self.a.get(x).children());
        }
        Ok(out)
    }

    fn while_end_facts(&mut self, outer: usize) -> Result<Vec<(E, E)>> {
        let mut out = vec![];
        for i in 0..self.while_facts.len() {
            let len = self.while_facts[i].0.len();
            let mut same = len <= outer;
            for at in 0..len.min(outer) {
                let (a, b) = (self.while_facts[i].0[at], self.ctx[at].1);
                same = same && (a == b || self.a.alike(a, b)?);
            }
            if same {
                let up = (outer - len) as u32;
                let (pr, ty) = (self.while_facts[i].1, self.while_facts[i].2);
                out.push((self.a.shift(pr, up)?, self.a.shift(ty, up)?));
            }
        }
        Ok(out)
    }

    fn kept_fact(&mut self, x: E, state: KeptType) -> Result<(E, E)> {
        let (now, _) = self.variables_of(x, state)?;
        let proof = self.a.put(Global(state.id + PROOF, state.levels))?;
        let claim = self.a.put(App(state.family, now))?;
        Ok((self.a.apply(proof, &[state.plain, state.family, x])?, self.a.beta(claim)?))
    }

    /// Prove a goal behind loops that kept something. The result of a loop is a
    /// large term, and all that is known of it is its claim. So `prove` sees a
    /// variable in its place, and the facts that mention it as they are about that.
    pub(super) fn with_after(&mut self, goal: E, d: usize, mut prove: impl FnMut(&mut Self, E) -> Result<E>) -> Result<Option<E>> {
        let (outer, mut loops) = (self.ctx.len(), vec![]);
        for i in 0..self.after.len() {
            let mut same = self.after[i].ctx.len() <= outer;
            for at in 0..self.after[i].ctx.len().min(outer) {
                // An entry can have been written out with what its holes are.
                let (a, b) = (self.after[i].ctx[at], self.ctx[at].1);
                same = same && (a == b || self.a.alike(a, b)?);
            }
            let x = &self.after[i];
            if same { loops.push((x.ctx.len(), x.state, x.ty, x.stmt, x.guesses.clone(), x.name)) }
        }
        if loops.is_empty() { return Ok(None) }
        let mut facts = self.claims_in_scope(d)?;
        facts.extend(self.while_end_facts(outer)?);
        let before = self.ctx.clone();
        // Each state as a term over those before it.
        let mut states: Vec<E> = vec![];
        let normalize = |el: &mut Self, x: E| -> Result<E> {
            if el.first.is_some() { el.first_proofs_at(x, outer) } else { el.a.zonk(x) }
        };
        let without = |el: &mut Self, states: &[E], mut x: E| -> Result<E> {
            x = normalize(el, x)?;
            for &state in states { x = el.a.in_place_of(state, x)?; }
            Ok(x)
        };
        let mut types = vec![];
        for &(depth, state, ty, ..) in &loops {
            let [state, ty] = [self.a.shift(state, (outer - depth) as u32)?, self.a.shift(ty, (outer - depth) as u32)?];
            let (state, ty) = (without(self, &states, state)?, without(self, &states, ty)?);
            states.push(state);
            types.push(ty);
        }
        let n = states.len() as u32;
        // An entry about such a state is a fact with a variable, and isn't looked at itself.
        let mut hidden = vec![];
        for i in loops[0].0..outer {
            let ty = self.a.shift(self.ctx[i].1, (outer - i) as u32)?;
            let base = normalize(self, ty)?;
            if without(self, &states, base)? == self.a.shift(base, n)? { continue }
            facts.push((self.a.put(Var((outer - 1 - i) as u32))?, base));
            hidden.push(i);
        }
        for i in hidden { self.ctx[i].1 = E::NAT; }
        let (known, around, starts) = (self.facts.len(), self.kept_at.len(), self.starts.len());
        for (i, x) in loops.iter().enumerate() {
            if let Some(name) = x.5 { self.starts.push((outer + i, name)) } else { self.results.push(outer + i) }
        }
        self.ctx.extend(types.into_iter().map(|ty| (None, ty)));
        let (mut proofs, mut lost) = (vec![], vec![]);
        let result = (|| {
            for (i, (_, _, _, stmt, guesses, _)) in loops.into_iter().enumerate() {
                let ty = self.ctx[outer + i].1;
                let by = n - i as u32;
                let ty = self.a.shift(ty, by)?;
                let state = self.a.kept_state_type(self.module, ty).ok_or("expected the state of a loop")?;
                let x = self.a.put(Var(by - 1))?;
                let mut whole = self.kept_fact(x, state)?;
                for (i, &guess) in guesses.iter().enumerate() {
                    let mut one = whole;
                    if i + 1 < guesses.len() {
                        let [first, more] = self.a.head_args(whole.1).1[..] else { return Err("expected what a loop keeps".into()) };
                        one = (self.a.projection(self.module, whole.0, whole.1, "left")?.0, first);
                        whole = (self.a.projection(self.module, whole.0, whole.1, "right")?.0, more);
                    }
                    if self.module.kept.borrow().lost.contains(&(stmt, guess)) {
                        lost.push((guess, one.1));
                        continue
                    }
                    self.kept_at.push(Known { at: self.ctx.len(), stmt, guesses: vec![guess] });
                    let claim = self.a.shift(one.1, proofs.len() as u32)?;
                    self.ctx.push((None, claim));
                    proofs.push(one.0);
                }
            }
            for (proof, ty) in facts {
                let ty = without(self, &states, ty)?;
                let ty = self.a.shift(ty, proofs.len() as u32)?;
                self.ctx.push((None, ty));
                proofs.push(self.a.shift(proof, n)?);
            }
            let goal = without(self, &states, goal)?;
            let goal = self.a.shift(goal, proofs.len() as u32)?;
            let proof = match prove(self, goal) {
                Ok(proof) => proof,
                Err(e) => {
                    if !e.is_resource_error() && !e.wants_more() && !self.guessing_kept { self.nearly_after(&lost, proofs.len() as u32, goal, &mut prove)?; }
                    return Err(e)
                }
            };
            self.note_kept(proof)?;
            self.a.zonk(proof)
        })();
        *self.ctx = before;
        self.facts.truncate(known);
        self.kept_at.truncate(around);
        self.starts.truncate(starts);
        self.results.retain(|&at| at < outer);
        let mut x = result?;
        for (i, &proof) in proofs.iter().enumerate().rev() {
            let proof = self.a.shift(proof, i as u32)?;
            x = self.a.sub(x, proof)?;
        }
        for &state in states.iter().rev() { x = self.a.sub(x, state)?; }
        Ok(Some(x))
    }

    /// Nothing that the loops keep proves this goal. Look whether something
    /// would that they don't keep, to say it in the message.
    fn nearly_after(&mut self, lost: &[(Guess, E)], by: u32, goal: E, prove: &mut dyn FnMut(&mut Self, E) -> Result<E>) -> Result<()> {
        for start in [false, true] {
            if !self.module.kept.borrow().tells_more(start) { return Ok(()) }
            let some: Vec<_> = lost.iter().filter(|(g, claim)| (g.bound == Bound::Start) == start && !self.says_little(*g, *claim)).map(|x| x.1).collect();
            let (at, n) = (self.ctx.len(), some.len());
            if n == 0 { continue }
            for (i, claim) in some.into_iter().enumerate() {
                let claim = self.a.shift(claim, by + i as u32)?;
                self.ctx.push((None, claim));
            }
            let goal = self.a.shift(goal, n as u32)?;
            if let Ok(proof) = self.tried(|el| prove(el, goal))? {
                for i in 0..n {
                    if !self.a.depends_on(proof, (n - 1 - i) as u32, 0)? { continue }
                    let text = self.format_local(self.ctx[at + i].1, at + i);
                    self.module.kept.borrow_mut().near = Some((start, text));
                    break
                }
            }
            self.ctx.truncate(at);
        }
        Ok(())
    }

    /// That a variable stays below the `0` where it starts is no help to anyone.
    fn says_little(&self, g: Guess, claim: E) -> bool {
        // The two sides come last. Before them can be a type.
        g.bound == Bound::Start && self.a.head_args(claim).1.iter().rev().take(2).any(|&x| self.is_literal(x))
    }

    /// Remember which claims about the loops around this place a proof uses.
    pub(super) fn note_kept(&mut self, proof: E) -> Result<()> {
        if self.kept_at.is_empty() { return Ok(()) }
        let (n, and) = (self.ctx.len(), self.module.library(LOGIC, "And"));
        let (mut seen, mut used) = (heather_k1::hash::HashSet::default(), vec![]);
        let mut todo = vec![(self.a.zonk(proof)?, 0)];
        while let Some((x, depth)) = todo.pop() {
            self.a.tick(0)?;
            if self.a.is_closed(x) || !seen.insert((x, depth)) { continue }
            // `left(right(h))` is the second of the claims.
            let (mut inside, mut path) = (x, vec![]);
            while let (Global(id, _), args) = self.a.head_args(inside) && let [_, _, of] = args[..]
                && let Some(&(family, _)) = self.module.observations.get(&id) && Some(family) == and
            {
                path.push(id - family - 2);
                inside = of;
            }
            if let Var(i) = self.a.get(inside) {
                let Some(level) = (n as u32 + depth).checked_sub(i + 1).filter(|_| i >= depth) else { continue };
                let Some(known) = self.kept_at.iter().find(|k| k.at == level as usize) else { continue };
                let (rights, all) = (path.iter().rev().take_while(|&&p| p == 1).count(), &known.guesses);
                let one = path.len() > rights || rights + 1 == all.len();
                used.extend(all.iter().enumerate().filter(|&(i, _)| !one || i == rights).map(|(_, &g)| (known.stmt, g)));
                continue
            }
            let mut inner = vec![];
            self.a.get(x).map(|y, binds| { inner.push((y, depth + binds)); Ok(y) })?;
            todo.extend(inner);
        }
        self.module.kept.borrow_mut().used.extend(used);
        Ok(())
    }

    /// The variables of a state. So `now.lo` and `f(now)` mean the same with
    /// and without a claim about `now`.
    pub(super) fn variables_of(&mut self, x: E, state: KeptType) -> Result<(E, E)> {
        if let (Global(id, _), args) = self.a.head_args(x) && id == state.id + MAKE && let [_, _, now, _] = args[..] { return Ok((now, state.plain)) }
        let now = self.a.put(Global(state.id + NOW, state.levels))?;
        Ok((self.a.apply(now, &[state.plain, state.family, x])?, state.plain))
    }

    /// The other way: a state from the variables. What the loop keeps has to be
    /// true for them.
    pub(super) fn state_from(&mut self, now: E, state: KeptType, d: usize) -> Result<E> {
        if let (Global(id, _), args) = self.a.head_args(now) && id == state.id + NOW && let [_, family, x] = args[..]
            && self.tried(|el| el.equate(family, state.family))?.is_ok() { return Ok(x) }
        let claim = self.a.put(App(state.family, now))?;
        let claim = self.a.plain(self.module, claim, d)?;
        // Nothing in the source says that this takes a tactic.
        self.module.asked.set(true);
        let proof = self.by_call("omega", &[], claim, d).map_err(|mut e| {
            if e.message.starts_with("omega: ") {
                let claim = self.format_plain(claim, self.ctx.len());
                e.message = format!("the loop keeps `{claim}`, so this has to be true here: {}", &e.message[7..]);
            }
            e
        })?;
        let make = self.a.put(Global(state.id + MAKE, state.levels))?;
        self.a.apply(make, &[state.plain, state.family, now, proof])
    }

    /// A function on the variables, where one on states is expected.
    pub(super) fn on_states(&mut self, x: E, u: E, t: E) -> Result<Option<E>> {
        let (Pi(from, _), Pi(dom, rest)) = (self.a.get(self.a.solved(u)), self.a.get(self.a.solved(t))) else { return Ok(None) };
        if self.a.kept_state_type(self.module, dom).is_none() || self.a.kept_state_type(self.module, from).is_some() || self.a.open_head(from) { return Ok(None) }
        self.ctx.push((None, dom));
        let (lifted, v) = (self.a.shift(dom, 1)?, self.a.put(Var(0))?);
        let state = self.a.kept_state_type(self.module, lifted).ok_or("expected the state of a loop")?;
        let (now, plain) = self.variables_of(v, state)?;
        let (f, ty) = (self.a.shift(x, 1)?, self.a.shift(self.a.solved(u), 1)?);
        let Pi(from, to) = self.a.get(ty) else { unreachable!() };
        let to = self.a.sub(to, now)?;
        let same = self.equate(from, plain).and_then(|()| self.equate(to, rest));
        self.ctx.pop();
        same?;
        let call = self.a.put(App(f, now))?;
        let call = self.a.beta(call)?;
        self.a.put(Lam(dom, call)).map(Some)
    }

    /// What is known about a state in scope, or what the entry says that has the
    /// proof for a loop around this place. In words for a message: `now.hi <= len(xs)`.
    pub(super) fn kept_shown(&mut self, msg: &mut super::print::Message, at: usize) -> Option<String> {
        if self.kept_at.iter().any(|k| k.at == at) { return Some(self.local_in_message(msg, self.ctx[at].1, at)) }
        self.ctx[at].0?;
        let state = self.a.kept_state_type(self.module, self.ctx[at].1)?;
        let (plain, family, x) = (self.a.shift(state.plain, 1).ok()?, self.a.shift(state.family, 1).ok()?, self.a.put(Var(0)).ok()?);
        let now = self.a.put(Global(state.id + NOW, state.levels)).and_then(|f| self.a.apply(f, &[plain, family, x])).ok()?;
        let claim = self.a.put(App(family, now)).ok()?;
        Some(self.plain_in_message(msg, claim, at + 1))
    }
}

/// `Loop::KeptState<plain>(family)`
#[derive(Clone, Copy)]
pub(super) struct KeptType { id: u32, levels: u32, pub plain: E, family: E }

impl Arena {
    /// The parts of this type, if it is the state of a loop that keeps something.
    pub(super) fn kept_state_type(&mut self, module: &Module, ty: E) -> Option<KeptType> {
        // A hole that is filled still stands there, with its context as arguments.
        let ty = if matches!(self.head_of(ty), Meta(_)) && !self.open_head(ty) { self.zonk(ty).ok()? } else { ty };
        let Global(id, levels) = self.head_of(ty) else { return None };
        if module.families.get(&id)?.owner != KEPT || module.library(LOOP, KEPT) != Some(id) { return None }
        let [plain, family] = self.head_args(ty).1[..] else { return None };
        Some(KeptType { id, levels, plain, family })
    }

    /// The variables, where `t` is a state or takes them from one. In a message
    /// the type of a state is that of the variables too.
    pub(super) fn state_shown(&self, module: &Module, mut t: E, message: bool) -> E {
        while let Global(id, _) = self.head_of(t) {
            let of = module.observations.get(&id).map(|x| x.0).or_else(|| module.built_by(id)).unwrap_or(id);
            if module.families.get(&of).is_none_or(|f| f.owner != KEPT) || module.library(LOOP, KEPT) != Some(of) { break }
            let args = self.head_args(t).1;
            t = match (id - of, &args[..]) {
                (0, &[plain, _]) if message => plain,
                (MAKE, &[_, _, now, _]) if message => now,
                (NOW, &[_, _, x]) => x,
                _ => break,
            };
        }
        t
    }
}
