//! Compare calls before unfolding them, as the kernel does in its own
//! `calls.rs`. Two calls of one definition are equal when their arguments
//! are, and unfolding can cost millions of steps.
//!
//! The arguments of `f(?a)` and `f(b)` need not be equal for the calls to be, so
//! filling `?a` with `b` is a guess, which could reject a term that has another
//! solution. `try_arguments` never fills a hole or a universe. It only finds a
//! quick yes. `agree_by_arguments` guesses. If the declaration then fails, it is
//! checked again without guesses (`Module::retry_certain`).
use super::*;

/// The most steps to spend on the arguments of one pair of calls. A definition
/// may ignore an argument that would take forever to evaluate.
pub(super) const TRIAL: usize = 1 << 20;
/// Why an attempt stopped at a hole.
pub(super) const UNDECIDED: &str = "undecided";

impl Arena {
    /// Look for a quick yes, and return `None` if there is one. Otherwise
    /// return both terms with the definitions at their heads unfolded.
    ///
    /// They unfold one at a time, the newest first. An older definition can't
    /// mention a newer, so this is how two sides reach a call they share.
    pub(super) fn unlike(&mut self, module: &Module, mut x: E, mut y: E, d: usize) -> Result<Option<(E, E)>> {
        while let (Some((i, l)), Some((j, r))) = (self.call(module, x)?, self.call(module, y)?) {
            (x, y) = (l, r);
            if i == j && self.same_head_levels(x, y)? && self.try_arguments(module, x, y, d)? { return Ok(None); }
            // Keep a fast operation whole, so that the kernel can evaluate it.
            if module.db.borrow().shortcut(i.max(j)) { break; }
            if i >= j { x = self.unfold(module, x)?; }
            if j >= i { y = self.unfold(module, y)?; }
            if self.alike(x, y)? { return Ok(None); }
        }
        // Two matches that wait on the same value are equal part by part, and
        // evaluating what they wait on can be the expensive part.
        if let ((Rec(i, _), xs), (Rec(j, _), ys)) = (self.head_args(x), self.head_args(y))
            && i == j && xs.len() == ys.len() && self.try_arguments(module, x, y, d)? { return Ok(None); }
        // A Nat recursion is an eliminator of its own. If only the
        // inputs differ, try them before reducing both recursions.
        if let (ElimNat(m, z, s, n), ElimNat(h, b, t, k)) = (self.get(x), self.get(y))
            && (m, z, s) == (h, b, t)
            && self.quick_agreement(x, y, |a| a.compare(module, n, k, d + 1, false))? { return Ok(None) }
        Ok(Some((x, y)))
    }

    /// Whether the universe arguments of two calls of one definition already
    /// agree. When they differ (for example an unused open universe parameter),
    /// let `unlike` unfold the definition instead of aborting an enclosing
    /// congruence check with `UNDECIDED`.
    fn same_head_levels(&mut self, x: E, y: E) -> Result<bool> {
        let (Global(_, l), Global(_, r)) = (self.head_of(x), self.head_of(y)) else { return Ok(false) };
        match self.levels.agree(l, r) {
            Ok(()) => Ok(true),
            Err(e) if e.message == UNDECIDED => Ok(false),
            Err(e) => Err(e),
        }
    }

    /// An operation of a known instance is the function that the instance
    /// names: at `Int`, `x + y` from a theorem about any ring is `iadd(x, y)`.
    /// Also the instance's hole, if that is still to be found.
    pub(super) fn settle(&mut self, module: &Module, x: E, d: usize) -> Result<(E, Option<solve::MetaId>)> {
        let mut now = x;
        loop {
            self.tick(d)?;
            let (Global(proj, _), args) = self.head_args(now) else { return Ok((now, None)) };
            let Some(&(id, _)) = module.observations.get(&proj) else { return Ok((now, None)) };
            let family = &module.families[&id];
            let at = family.params.len() + family.indices;
            if !family.class || !family.eta || args.len() <= at { return Ok((now, None)) }
            let instance = self.whnf(module, args[at], d + 1)?;
            let (head, fields) = self.head_args(instance);
            if !matches!(head, Global(c, _) if c == id + 1) {
                // A parent of an instance that is still to be found waits for it too.
                let mut root = instance;
                loop {
                    match self.head_args(root) {
                        (Meta(m), _) => return Ok((now, Some(m))),
                        (Global(p, _), xs) if let Some(&(id, _)) = module.observations.get(&p)
                            && let Some(&x) = xs.get(module.families[&id].params.len() + module.families[&id].indices) => root = self.zonk(x)?,
                        _ => return Ok((now, None)),
                    }
                }
            }
            let Some(&value) = fields.get(family.params.len() + (proj - id - 2) as usize) else { return Ok((now, None)) };
            let next = self.apply(value, &args[at + 1..])?;
            now = self.beta(next)?;
        }
    }

    /// What the instance says in the place of `Shape(0).Round(f)`, if that is a
    /// claim and the instance is known. One with a sign, as `x ≈ y`, stays.
    fn claimed(&mut self, module: &Module, x: E, d: usize) -> Result<Option<E>> {
        let (Global(field, ls), args) = self.head_args(x) else { return Ok(None) };
        let Some(&(id, _)) = module.observations.get(&field) else { return Ok(None) };
        let family = &module.families[&id];
        let (at, i) = (family.params.len() + family.indices, (field - id - 2) as usize);
        if !family.class || !family.eta || args.len() <= at || i < family.parents.len() || family.operators.iter().any(|o| o.1 == i) { return Ok(None) }
        let ty = module.db.borrow().decl_type(field).map_err(|_| "unknown declaration")?;
        let mut ty = self.import(module, ty, ls, 0)?;
        for &x in &args {
            let Pi(_, rest) = self.get(ty) else { return Ok(None) };
            ty = self.sub(rest, x)?;
        }
        if !matches!(self.get(ty), Sort(_)) { return Ok(None) }
        let instance = self.whnf(module, args[at], d + 1)?;
        let (Global(ctor, _), fields) = self.head_args(instance) else { return Ok(None) };
        if ctor != id + 1 { return Ok(None) }
        let Some(&value) = fields.get(family.params.len() + i) else { return Ok(None) };
        self.apply(value, &args[at + 1..]).map(Some)
    }

    /// [Self::stated], for a goal that begins with such a field.
    pub(super) fn said(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        let mut head = self.solved(x);
        while let App(f, _) = self.get(head) { head = self.solved(f); }
        if !matches!(self.get(head), Global(id, _) if module.observations.contains_key(&id)) { return Ok(x) }
        let now = self.zonk(x)?;
        if self.claimed(module, now, d)?.is_none() { return Ok(x) }
        self.stated(module, now, d)
    }

    /// A goal with what instances say in the place of [Self::claimed]. The
    /// steps that are plain to see are done there, and nothing else is.
    pub(super) fn stated(&mut self, module: &Module, x: E, d: usize) -> Result<E> {
        let x = self.zonk(x)?;
        self.stated_in(module, x, &mut heather_k1::hash::HashMap::default(), d)
    }

    fn stated_in(&mut self, module: &Module, x: E, memo: &mut heather_k1::hash::HashMap<E, E>, d: usize) -> Result<E> {
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        self.tick(d)?;
        let y = if let Some(said) = self.claimed(module, x, d)? {
            let plain = self.plain(module, said, d + 1)?;
            self.stated_in(module, plain, memo, d + 1)?
        } else {
            let node = self.get(x).map(|c, _| self.stated_in(module, c, memo, d + 1))?;
            if node == self.get(x) { x } else { let name = self.labelled(x); self.binder(node, name)? }
        };
        memo.insert(x, y);
        Ok(y)
    }

    /// [Self::settle] everywhere in a term.
    pub(super) fn settle_all(&mut self, module: &Module, x: E, memo: &mut heather_k1::hash::HashMap<E, E>, d: usize) -> Result<E> {
        self.tick(d)?;
        if let Some(&y) = memo.get(&x) { return Ok(y) }
        let y = self.settle(module, x, d)?.0;
        let node = self.get(y).map(|c, _| self.settle_all(module, c, memo, d + 1))?;
        let y = if node == self.get(y) { y } else { self.put(node)? };
        memo.insert(x, y);
        Ok(y)
    }

    /// The definition at the head of `x`, and `x` with functions written out
    /// in place applied.
    fn call(&mut self, module: &Module, x: E) -> Result<Option<(u32, E)>> {
        let mut head = self.solved(x);
        while let App(f, _) = self.get(head) {
            self.tick(0)?;
            head = self.solved(f);
        }
        if !matches!(self.get(head), Global(..) | Lam(..)) { return Ok(None); }
        let x = self.beta(x)?;
        let mut head = x;
        while let App(f, _) = self.get(head) { head = f; }
        let Global(id, _) = self.get(head) else { return Ok(None) };
        Ok(matches!(module.definitions.get(id as usize), Some(Some(_))).then_some((id, x)))
    }
    pub(super) fn unfold(&mut self, module: &Module, x: E) -> Result<E> {
        let (Global(id, ls), args) = self.head_args(x) else { return Ok(x) };
        let Some(&Some(body)) = module.definitions.get(id as usize) else { return Ok(x) };
        let f = self.import(module, body, ls, 0)?;
        let x = self.apply(f, &args)?;
        self.beta(x)
    }

    /// Whether two calls of one definition have equal arguments.
    fn try_arguments(&mut self, module: &Module, x: E, y: E, d: usize) -> Result<bool> {
        self.quick_agreement(x, y, |a| a.same_arguments(module, x, y, d))
    }

    /// Look for a sufficient condition for equality without filling holes.
    /// On a mismatch the caller still has to compare the results.
    fn quick_agreement(&mut self, x: E, y: E, compare: impl FnOnce(&mut Self) -> Result<()>) -> Result<bool> {
        if self.abandoned.contains(&(x, y)) { return Ok(false); }
        // An attempt within an attempt shares its limits, and running out
        // ends both. Otherwise nested calls could each use up a full share.
        let most = if self.proving { TRIAL / 64 } else { TRIAL };
        let limit = if self.trying { self.levels.fuel } else { (self.levels.fuel / 8).min(most) };
        let rest = self.levels.fuel - limit;
        let outer = std::mem::replace(&mut self.trying, true);
        self.levels.fuel = limit;
        self.next_ask = self.next_ask.saturating_sub(rest);
        let answer = compare(self);
        self.levels.fuel += rest;
        self.next_ask = self.next_ask.saturating_add(rest);
        self.trying = outer;
        match answer {
            Ok(()) => Ok(true),
            Err(e) if e.message == "type mismatch" => Ok(false),
            Err(e) if outer => Err(e),
            Err(e) if [UNDECIDED, "fuel", "depth"].contains(&&*e.message) => {
                self.abandoned.insert((x, y));
                Ok(false)
            }
            Err(e) => Err(e),
        }
    }
    fn same_arguments(&mut self, module: &Module, x: E, y: E, d: usize) -> Result<()> {
        let ((f, xs), (g, ys)) = (self.head_args(x), self.head_args(y));
        let ((Global(_, l), Global(_, r)) | (Rec(_, l), Rec(_, r))) = (f, g) else { return Err("type mismatch".into()) };
        ensure(xs.len() == ys.len(), "type mismatch")?;
        self.levels.agree(l, r)?;
        for (i, pair) in xs.into_iter().zip(ys).enumerate() { self.compare_argument(module, f, i, pair, d, false)?; }
        Ok(())
    }

    /// The same for a step on the way. If it fails, nothing has changed.
    pub(super) fn agree_by_arguments(&mut self, module: &Module, x: E, y: E, d: usize, defer: bool) -> Result<bool> {
        if self.unsolved(x)? + self.unsolved(y)? == 0 { return Ok(false) }
        if self.call(module, x)?.is_none() && self.call(module, y)?.is_none() && !self.same_match(x, y) && !self.same_observation(module, x, y) { return Ok(false) }
        let mark = self.mark();
        let open = self.open_other();
        // Arguments are often calls themselves, as in a chain of `::`, so
        // inner attempts must not run out much sooner.
        let share = if self.nested { 2 } else { 8 };
        let most = if self.proving { TRIAL / 16 } else { TRIAL };
        let rest = self.levels.fuel - (self.levels.fuel / share).min(most);
        let nested = std::mem::replace(&mut self.nested, true);
        self.levels.fuel -= rest;
        self.next_ask = self.next_ask.saturating_sub(rest);
        let result = self.same_call(module, x, y, d, defer);
        self.nested = nested;
        self.levels.fuel += rest;
        self.next_ask = self.next_ask.saturating_add(rest);
        if matches!(result, Ok(true)) && self.open_other() <= open {
            module.presumed.set(true);
            return Ok(true)
        }
        self.rollback(mark);
        match result {
            Err(e) if !["type mismatch", "fuel", "depth", "scope escape", "non-pattern", UNDECIDED].contains(&&*e.message) => Err(e),
            _ => Ok(false),
        }
    }

    /// Make two calls of one function equal by filling holes in their arguments.
    pub(super) fn same_call(&mut self, module: &Module, x: E, y: E, d: usize, defer: bool) -> Result<bool> {
        // Unfold one side until it calls the function that the other side,
        // which has holes, calls.
        if self.same_match(x, y) || self.same_observation(module, x, y) { return self.same_parts(module, x, y, d, defer) }
        let first = if self.unsolved(x)? != 0 { self.call(module, x)? } else { None };
        let ((i, x), y) = match first {
            Some(call) => (call, y),
            None if self.unsolved(y)? != 0 && let Some(call) = self.call(module, y)? => (call, x),
            None => return Ok(false),
        };
        let y = self.expose(module, y, &|k| k == i, d + 1)?;
        if !matches!(self.head_of(y), Global(j, _) if j == i) { return Ok(false) }
        self.same_parts(module, x, y, d, defer)
    }

    /// In a pair of equations, `run(x).fst` and `run(y).fst` may reveal
    /// the instance for `run` before computing either record. Equating the
    /// calls is a guess. A field can forget some of its input.
    pub(super) fn projected_calls(&self, module: &Module, a: E, b: E) -> Option<(E, E)> {
        let ((Global(i, _), xs), (Global(j, _), ys)) = (self.head_args(a), self.head_args(b)) else { return None };
        if i != j { return None }
        let &(id, _) = module.observations.get(&i)?;
        let family = &module.families[&id];
        let at = family.params.len() + family.indices;
        if family.class || xs.len() != at + 1 || ys.len() != at + 1 { return None }
        let (x, y) = (xs[at], ys[at]);
        matches!((self.head_of(x), self.head_of(y)), (Global(f, _), Global(g, _))
            if f == g && matches!(module.definitions.get(f as usize), Some(Some(_)))).then_some((x, y))
    }

    /// Whether both sides match on a value of one type.
    fn same_match(&self, x: E, y: E) -> bool {
        matches!((self.head_of(x), self.head_of(y)), (Rec(i, _), Rec(j, _)) if i == j)
    }

    /// Whether both sides call the same class method applied to value arguments.
    /// Zero-argument projections like `Decide::bit` are excluded because multiple
    /// distinct instances (e.g. `Decide::bool_dec(d.bit)` and `d`) share one bit.
    pub(super) fn same_observation(&self, module: &Module, x: E, y: E) -> bool {
        let ((f, xs), (g, ys)) = (self.head_args(x), self.head_args(y));
        matches!((f, g), (Global(i, _), Global(j, _))
            if i == j && module.observations.get(&i)
                .and_then(|(fam, _)| module.families.get(fam))
                .is_some_and(|fam| fam.class && xs.len() > fam.params.len() + fam.indices + 1 && ys.len() > fam.params.len() + fam.indices + 1))
    }

    fn same_parts(&mut self, module: &Module, x: E, y: E, d: usize, defer: bool) -> Result<bool> {
        let ((f, xs), (g, ys)) = (self.head_args(x), self.head_args(y));
        let ((Global(_, l), Global(_, r)) | (Rec(_, l), Rec(_, r))) = (f, g) else { return Ok(false) };
        if xs.len() != ys.len() { return Ok(false) }
        for i in 0..self.levels.args(l).len() {
            let (l, r) = (self.levels.args(l)[i], self.levels.args(r)[i]);
            self.levels.unify(l, r)?;
        }
        for (i, pair) in xs.into_iter().zip(ys).enumerate() { self.compare_argument(module, f, i, pair, d, defer)?; }
        Ok(true)
    }
}

#[test]
fn congruence_unfolds_inner_def_with_unused_open_universe() -> Result<()> {
    let mut module = Module::default();
    let ast = s::parse_file(
        "fn carry<A>(P: A -> Sort, a, b: A, p: a == b, h: P(a)) -> P(b) { J(λ (x: A, _: a == x) => P(x), h, p) }
         fn outer(x: Nat) -> Nat { match x { 0 => 0, Succ(k) => Succ(outer(k)) } }
         inductive Box<A> { mk(x: A) }
         fn make_box<A>(x: A) -> Box<A> { Box::mk(x) }
         fn outer_box<A>(b: Box<A>) -> Box<A> { b }"
    );
    module.extend_with(&ast, drop)?;
    let carry = module.names.get("carry").unwrap();
    let outer = module.names.get("outer").unwrap();
    let make_box = module.names.get("make_box").unwrap();
    let outer_box = module.names.get("outer_box").unwrap();

    let mut a = Arena::default();
    a.reset();
    let nat = a.put(Nat)?;
    let p_fn = a.put(Lam(nat, nat))?;
    let zero = a.put(Zero)?;
    let refl = a.put(Refl(nat, zero))?;

    // `carry` has two universe parameters (`A: Sort u`, `P: A -> Sort v`) whose
    // `J` body does not mention them. Two calls with distinct open universe
    // lists must not abort congruence on enclosing `outer(...)`.
    let l1 = a.levels.fresh_args(module.arity(carry))?;
    let l2 = a.levels.fresh_args(module.arity(carry))?;
    assert!(a.levels.agree(l1, l2).is_err());
    let c1 = a.put(Global(carry, l1))?;
    let c1 = a.apply(c1, &[nat, p_fn, zero, zero, refl, zero])?;
    let c2 = a.put(Global(carry, l2))?;
    let c2 = a.apply(c2, &[nat, p_fn, zero, zero, refl, zero])?;
    let o = a.put(Global(outer, 0))?;
    let call1 = a.put(App(o, c1))?;
    let call2 = a.put(App(o, c2))?;
    assert!(a.try_arguments(&module, call1, call2, 0)?);
    // `try_arguments` must not have unified the open universes.
    assert!(a.levels.agree(l1, l2).is_err());

    // Conversely, when the inner definition's body actually mentions the open
    // universe (here `Box::mk@{u1}` vs `Box::mk@{u2}`), `try_arguments` must
    // still refuse to equate the calls and leave the universes open.
    let ls1 = a.levels.fresh_args(module.arity(make_box))?;
    let ls2 = a.levels.fresh_args(module.arity(make_box))?;
    let b1 = a.put(Global(make_box, ls1))?;
    let b1 = a.apply(b1, &[nat, zero])?;
    let b2 = a.put(Global(make_box, ls2))?;
    let b2 = a.apply(b2, &[nat, zero])?;
    let ls_ob = a.levels.fresh_args(module.arity(outer_box))?;
    let ob = a.put(Global(outer_box, ls_ob))?;
    let ob = a.put(App(ob, nat))?;
    let o1 = a.put(App(ob, b1))?;
    let o2 = a.put(App(ob, b2))?;
    assert!(!a.try_arguments(&module, o1, o2, 0)?);
    assert!(a.levels.agree(ls1, ls2).is_err());
    Ok(())
}

#[test]
fn the_same_recursion_can_compare_its_inputs_first() -> Result<()> {
    let module = Module::default();
    let mut a = Arena::default();
    a.reset();
    a.levels.raise(crate::GAS as usize);
    let (nat, zero, v) = (a.put(Nat)?, a.put(Zero)?, a.put(Var(0))?);
    let motive = a.put(Lam(nat, nat))?;
    // down(n) returns zero after n calls. Two different inputs can agree.
    let id = a.put(Lam(nat, v))?;
    let step = a.put(Lam(nat, id))?;
    let n = a.put(Lit(384))?;
    let applied = a.put(App(id, n))?;
    let x = a.put(ElimNat(motive, zero, step, n))?;
    let y = a.put(ElimNat(motive, zero, step, applied))?;
    let before = a.levels.steps();
    a.attempt(&module, x, y, false)?;
    let steps = a.levels.steps() - before;
    assert!(steps < 150, "{steps} steps");

    let hole = a.fresh(&[], nat)?;
    let pending = a.put(ElimNat(motive, zero, step, hole))?;
    assert!(a.unlike(&module, x, pending, 0)?.is_some());
    assert_eq!(a.unsolved(hole)?, 1);
    let at_zero = a.put(ElimNat(motive, zero, step, zero))?;
    a.attempt(&module, x, at_zero, false)?;
    let different = a.put(ElimNat(motive, n, step, n))?;
    assert!(a.attempt(&module, x, different, false).is_err());
    Ok(())
}
