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
//! The state of such a loop is the library's `Loop::KeptState`, the variables with a
//! proof of the claims about them. So the claims go wherever the state goes:
//! `now.lo` still is a variable of the loop, and `omega` knows what is kept.
use super::*;
use loops::{Head, State};

const LOOP: &str = "std::core::loop";
const LOGIC: &str = "std::core::logic";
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

#[derive(Clone, Copy, PartialEq, Debug)]
enum Bound {
    /// The value of the variable before the loop.
    Start,
    /// This expression, where the loop begins.
    Side(Index),
}

/// `x <= b`, `x < b`, `b <= x` or `b < x`.
#[derive(Clone, Copy, PartialEq, Debug)]
struct Guess { var: usize, bound: Bound, strict: bool, below: bool }

/// A guess about a loop.
type Claim = (s::StmtId, Guess);

/// What is guessed about the loops of a declaration, between its tries.
#[derive(Default)]
pub(super) struct Found {
    on: bool,
    loops: Vec<(s::StmtId, Vec<Guess>)>,
    /// The guesses before those left that nothing used, if there were any.
    all: Option<Vec<(s::StmtId, Vec<Guess>)>>,
    /// Nothing is left out any more.
    settled: bool,
    /// What the proofs so far used, and which claim each used claim needs to
    /// be kept.
    used: Vec<Claim>,
    needs: Vec<(Claim, Claim)>,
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

/// A claim that is true after a loop, in this context.
pub(super) struct After { ctx: Vec<E>, proof: E, claim: E, of: Claim }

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
        *self.kept.get_mut() = Found { on: true, ..Found::default() };
        let mut result = Err(original);
        for _ in 0..TRIES {
            let found = self.kept.get_mut();
            if std::env::var_os("KEPT").is_some() { eprintln!("KEPT pass: {:?}", found.loops); }
            (found.used, found.needs, found.open) = (vec![], vec![], 0);
            let found = self.item(ast, root, accept, scratch)
                .or_else(|e| if e.message == AGAIN { Err(e) } else { self.retry_tactics(ast, root, accept, scratch, e) });
            match found {
                Ok(()) => { result = Ok(()); break }
                Err(e) if e.message == AGAIN => {}
                Err(e) if e.wants_more() => { result = Err(e); break }
                // A proof can fail without something that it didn't use.
                Err(e) => {
                    if std::env::var_os("KEPT").is_some() { eprintln!("KEPT stops: {} {:?}", e.message, e.shown); }
                    let found = self.kept.get_mut();
                    let Some(all) = found.all.take() else {
                        // The first error is solved if this is after the loop, or about something else.
                        if found.open == 0 && found.loops.iter().any(|l| !l.1.is_empty()) || !unproved(&e) && !e.resource { result = Err(e); }
                        break
                    };
                    (found.loops, found.settled) = (all, true);
                }
            }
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
    fn guesses(&mut self, stmt: s::StmtId) -> Option<&mut Vec<Guess>> { self.loops.iter_mut().find(|l| l.0 == stmt).map(|l| &mut l.1) }

    /// Whether something uses this claim, or keeps something that is used.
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

fn again() -> Box<Error> {
    let mut e = Box::<Error>::from(AGAIN);
    e.resource = true;
    e
}

impl Elab<'_, '_> {
    /// Leave out what nothing needed, once a declaration checks.
    pub(super) fn settle_kept(&mut self) -> Result<()> {
        let mut found = self.module.kept.borrow_mut();
        let found = &mut *found;
        if !found.on || found.settled { return Ok(()) }
        let wanted = found.wanted();
        let before = found.loops.clone();
        for (stmt, guesses) in &mut found.loops { guesses.retain(|&g| wanted.contains(&(*stmt, g))) }
        if found.loops == before { return Ok(()) }
        found.all.get_or_insert(before);
        Err(again())
    }

    /// The comparisons to begin with.
    fn guesses(&self, stmt: s::StmtId, head: Head, body: Index, slots: usize) -> Vec<Guess> {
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
        for test in tests { sides(self.ast, test, &mut bounds) }
        let mut out = vec![];
        for var in 0..slots {
            for bound in std::iter::once(Bound::Start).chain(bounds.iter().map(|&i| Bound::Side(i))) {
                for (below, strict) in [(true, false), (true, true), (false, false), (false, true)] { out.push(Guess { var, bound, strict, below }) }
            }
        }
        out
    }

    /// What a guess says. `input` are the variables in the loop, the last
    /// entries in scope, and `slots` those before it.
    fn guessed_claim(&mut self, g: Guess, input: &[usize], slots: &[usize], d: usize) -> Result<E> {
        let (x, ty) = self.read_slot(input[g.var])?;
        let (b, of) = match g.bound {
            Bound::Start => (self.read_slot(slots[g.var])?.0, ty),
            Bound::Side(i) if self.only_numbers(i) => (self.check(i, ty, d)?, ty),
            Bound::Side(i) => self.infer(i, d)?,
        };
        self.resolve_known()?;
        let (b, of) = (self.a.zonk(b)?, self.a.zonk(of)?);
        ensure(!self.a.depends_on(b, (input.len() - 1 - g.var) as u32, 0)?, "this compares a variable with itself")?;
        let mut sides = [(x, ty), (b, of)];
        let same = self.tried(|el| el.equate(ty, of))?.is_ok();
        for s in &mut sides {
            if self.is_nat(s.1, d)? { continue }
            // Only what has a position is a number for `omega`.
            let n = self.operator_at("Position", "position", s.1, &[s.0], d)?.ok_or("this isn't a number")?;
            if !same { *s = (n, E::NAT) }
        }
        let carrier = if self.is_nat(sides[0].1, d)? { E::NAT } else { sides[0].1 };
        let [low, high] = if g.below { [sides[0].0, sides[1].0] } else { [sides[1].0, sides[0].0] };
        ensure(g.strict || !matches!(self.a.get(low), Zero | Lit(0)), "this is always true")?;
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

    /// What this loop may keep, and the proof that it is true at the start.
    pub(super) fn keeping(&mut self, stmt: s::StmtId, head: Head, body: Index, slots: &[usize], plain: E, d: usize) -> Result<Option<(Keeping, E)>> {
        if !self.module.kept.borrow().on || slots.is_empty() { return Ok(None) }
        let guesses = self.module.kept.borrow_mut().guesses(stmt).cloned();
        let guesses = guesses.unwrap_or_else(|| self.guesses(stmt, head, body, slots.len()));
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
            let mut claim = match self.tried(|el| el.guessed_claim(g, &input, slots, d))? {
                Err(e) if e.wants_more() => return Err(e),
                Err(_) => continue,
                Ok(claim) => claim,
            };
            for k in (outer..self.ctx.len()).rev() { claim = self.a.put(Lam(self.ctx[k].1, claim))? }
            let mut there = false;
            for &(_, other) in &claims { there |= self.a.alike(claim, other)? }
            if !there { claims.push((g, claim)) }
        }
        self.ctx.truncate(outer);
        self.lets.truncate(lets);
        self.starts.truncate(starts);
        let mut k = Keeping { stmt, guesses: vec![], plain, family: E::NAT, ty: E::NAT, claims: vec![], outer };
        let mut start = vec![];
        for (g, claim) in claims {
            let goal = self.a.apply(claim, &values)?;
            let goal = self.a.beta(goal)?;
            if let Some(proof) = self.kept_proof((stmt, g), goal, d)? {
                k.guesses.push(g);
                k.claims.push(claim);
                start.push((proof, goal));
            }
        }
        {
            let mut found = self.module.kept.borrow_mut();
            if let Some(old) = found.guesses(stmt) { old.clone_from(&k.guesses) } else { found.loops.push((stmt, k.guesses.clone())) }
        }
        if k.guesses.is_empty() { return Ok(None) }
        let input = self.enter(&state, outer)?;
        let vars = (0..slots.len()).rev().map(|i| self.a.put(Var(i as u32))).collect::<Result<Vec<_>>>()?;
        let claims = self.claims_for(&k, &vars)?;
        let whole = self.joined_claims(&claims)?;
        debug_assert_eq!(input.len(), slots.len());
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

    /// Prove a claim for a state, and remember which other claims that uses.
    fn kept_proof(&mut self, claim: Claim, goal: E, d: usize) -> Result<Option<E>> {
        let before = self.module.kept.borrow().used.len();
        let sizes = (self.ctx.len(), self.lets.len(), self.facts.len());
        let proof = self.tried(|el| el.decrease(goal, d))?;
        self.ctx.truncate(sizes.0);
        self.lets.truncate(sizes.1);
        self.facts.truncate(sizes.2);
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

    /// The next state, from its variables in `slots`. If a round doesn't keep
    /// something, the declaration is read again without it.
    pub(super) fn next_kept(&mut self, k: &Keeping, slots: &[usize], now: E, d: usize) -> Result<E> {
        let mut values = vec![];
        for &i in slots { values.push(self.read_slot(i)?.0) }
        let goals = self.claims_for(k, &values)?;
        let (mut proofs, mut left) = (vec![], vec![]);
        for (goal, &g) in goals.into_iter().zip(&k.guesses) {
            if let Some(proof) = self.kept_proof((k.stmt, g), goal, d)? {
                proofs.push((proof, goal));
                left.push(g);
            }
        }
        if left.len() < k.guesses.len() {
            if let Some(old) = self.module.kept.borrow_mut().guesses(k.stmt) { *old = left }
            return Err(again())
        }
        let proof = self.joined_proofs(&proofs)?.0;
        self.kept_state(k, now, proof)
    }

    /// The variables after the loop. What it kept is still true for them.
    pub(super) fn after_loop(&mut self, k: &Keeping, state: E) -> Result<E> {
        let (now, mut proof) = self.parts_of_kept(k, state, 0)?;
        let (mut values, mut rest, mut f) = (vec![], now, k.claims[0]);
        while let Lam(_, body) = self.a.get(f) {
            f = body;
            values.push(if !matches!(self.a.get(f), Lam(..)) { rest.0 } else {
                let [first, more] = self.first_and_rest(rest.0, rest.1)?;
                rest = more;
                first.0
            });
        }
        let claims = self.claims_for(k, &values)?;
        let ctx: Vec<E> = self.ctx.iter().map(|x| x.1).collect();
        for (i, &claim) in claims.iter().enumerate() {
            let of = (k.stmt, k.guesses[i]);
            if i + 1 == claims.len() { self.after.push(After { ctx: ctx.clone(), proof, claim, of }); break }
            let whole = (proof, self.joined_claims(&claims[i..])?);
            let one = self.a.projection(self.module, whole.0, whole.1, "left")?.0;
            self.after.push(After { ctx: ctx.clone(), proof: one, claim, of });
            proof = self.a.projection(self.module, whole.0, whole.1, "right")?.0;
        }
        Ok(now.0)
    }

    /// What is true because a loop kept it: about a state in scope, as in a
    /// proof about the loop, and after a loop in this function.
    pub(super) fn kept_facts(&mut self) -> Result<Vec<(E, E)>> {
        let (mut out, n) = (vec![], self.ctx.len());
        for i in 0..n {
            let Some(state) = self.a.kept_state_type(self.module, self.ctx[i].1) else { continue };
            let (by, x) = ((n - i) as u32, self.a.put(Var((n - 1 - i) as u32))?);
            let args = [self.a.shift(state.plain, by)?, self.a.shift(state.family, by)?, x];
            let [now, kept] = [NOW, PROOF].map(|at| Global(state.id + at, state.levels));
            let (now, kept) = (self.a.put(now)?, self.a.put(kept)?);
            let now = self.a.apply(now, &args)?;
            let claim = self.a.put(App(args[1], now))?;
            out.push((self.a.apply(kept, &args)?, self.a.beta(claim)?));
        }
        Ok(out)
    }

    /// Those after a loop, with where they come from.
    fn after_facts(&mut self) -> Result<Vec<((E, E), Claim)>> {
        let (mut out, n) = (vec![], self.ctx.len());
        for i in 0..self.after.len() {
            let After { ctx, proof, claim, of } = &self.after[i];
            if ctx.len() > n || !ctx.iter().zip(self.ctx.iter()).all(|(a, b)| *a == b.1) { continue }
            let (by, proof, claim, of) = ((n - ctx.len()) as u32, *proof, *claim, *of);
            out.push(((self.a.shift(proof, by)?, self.a.shift(claim, by)?), of));
        }
        Ok(out)
    }

    /// Prove `goal` with what the loops before this place kept.
    pub(super) fn with_after(&mut self, goal: E, mut prove: impl FnMut(&mut Self, E) -> Result<E>) -> Result<Option<E>> {
        let facts = self.after_facts()?;
        if facts.is_empty() { return Ok(None) }
        let (given, n) = (facts.iter().map(|f| f.0).collect::<Vec<_>>(), facts.len());
        let goal = self.a.shift(goal, n as u32)?;
        let mut used = vec![];
        let proof = self.assuming(&given, None, |el| {
            let proof = prove(el, goal)?;
            for (i, f) in facts.iter().enumerate() { if el.a.depends_on(proof, (n - 1 - i) as u32, 0)? { used.push(f.1) } }
            Ok(proof)
        })?;
        self.module.kept.borrow_mut().used.extend(used);
        Ok(Some(proof))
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
        let claim = self.a.beta(claim)?;
        // Nothing in the source says that this takes a tactic.
        self.module.asked.set(true);
        let proof = self.by_call("omega", &[], claim, d).map_err(|mut e| {
            if e.message.starts_with("omega: ") {
                let claim = self.format_local(claim, self.ctx.len());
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

    /// What the loops around this place and those that a proof is about keep,
    /// in words for a message: `now.hi <= len(xs)`.
    pub(super) fn kept_shown(&mut self, at: usize) -> Option<String> {
        if self.kept_at.iter().any(|k| k.at == at) { return Some(self.format_local(self.ctx[at].1, at)) }
        let state = self.a.kept_state_type(self.module, self.ctx[at].1)?;
        let (family, x) = (self.a.shift(state.family, 1).ok()?, self.a.put(Var(0)).ok()?);
        let (plain, x) = (self.a.shift(state.plain, 1).ok()?, x);
        let now = self.a.put(Global(state.id + NOW, state.levels)).and_then(|f| self.a.apply(f, &[plain, family, x])).ok()?;
        let claim = self.a.put(App(family, now)).ok()?;
        Some(self.format_plain(claim, at + 1))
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
