//! Compare calls before unfolding them, as the kernel does in its own
//! `calls.rs`. Two calls of one definition are equal when their arguments
//! are, and unfolding can cost millions of steps.
//!
//! An attempt never fills a hole or a universe. The arguments of `f(?a)` and
//! `f(b)` need not be equal for the calls to be, so guessing could reject a
//! term that has another solution. Attempts only find a quick yes, and the
//! usual comparison decides everything else.
use super::*;

/// The most steps to spend on the arguments of one pair of calls. A definition
/// may ignore an argument that would take forever to evaluate.
const TRIAL: usize = 1 << 20;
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
            if i == j && self.try_arguments(module, x, y, d)? { return Ok(None); }
            // Keep a fast operation whole, so that the kernel can evaluate it.
            if module.db.borrow().shortcut(i.max(j)) { break; }
            if i >= j { x = self.unfold(module, x)?; }
            if j >= i { y = self.unfold(module, y)?; }
            if self.alike(x, y)? { return Ok(None); }
        }
        Ok(Some((x, y)))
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
            let at = family.params.len();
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
                            && let Some(&x) = xs.get(module.families[&id].params.len()) => root = self.zonk(x)?,
                        _ => return Ok((now, None)),
                    }
                }
            }
            let Some(&value) = fields.get(at + (proj - id - 2) as usize) else { return Ok((now, None)) };
            let next = self.apply(value, &args[at + 1..])?;
            now = self.beta(next)?;
        }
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

    /// Fill the holes of two terms so that they are the same call. The calls
    /// could be equal with other arguments, so this is a guess, for a proof
    /// by `Refl()` when nothing else fills them. In `f::loop == Loop::repeat(..)`
    /// it finds the parts of the loop.
    pub(super) fn match_calls(&mut self, module: &Module, mut x: E, mut y: E) -> Result<()> {
        while let (Some((i, l)), Some((j, r))) = (self.call(module, x)?, self.call(module, y)?) {
            (x, y) = (l, r);
            if i == j {
                let ((f, xs), (g, ys)) = (self.head_args(x), self.head_args(y));
                let (Global(_, l), Global(_, r)) = (f, g) else { break };
                ensure(xs.len() == ys.len(), "type mismatch")?;
                self.levels.unify_args(l, r)?;
                for (x, y) in xs.into_iter().zip(ys) { self.attempt(module, x, y, true)?; }
                return Ok(())
            }
            if i > j { x = self.unfold(module, x)?; } else { y = self.unfold(module, y)?; }
        }
        self.attempt(module, x, y, true)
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
        module.request_body(id);
        let Some(&Some(body)) = module.definitions.get(id as usize) else { return Ok(x) };
        let f = self.import(module, body, ls, 0)?;
        let x = self.apply(f, &args)?;
        self.beta(x)
    }

    /// Whether two calls of one definition have equal arguments.
    fn try_arguments(&mut self, module: &Module, x: E, y: E, d: usize) -> Result<bool> {
        if self.abandoned.contains(&(x, y)) { return Ok(false); }
        // An attempt within an attempt shares its limits, and running out
        // ends both. Otherwise nested calls could each use up a full share.
        let limit = if self.trying { self.levels.fuel } else { (self.levels.fuel / 8).min(TRIAL) };
        let rest = self.levels.fuel - limit;
        let outer = std::mem::replace(&mut self.trying, true);
        self.levels.fuel = limit;
        self.next_ask = self.next_ask.saturating_sub(rest);
        let answer = self.same_arguments(module, x, y, d);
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
        let (Global(_, l), Global(_, r)) = (f, g) else { return Err("type mismatch".into()) };
        ensure(xs.len() == ys.len(), "type mismatch")?;
        self.levels.agree(l, r)?;
        for (x, y) in xs.into_iter().zip(ys) { self.compare(module, x, y, d + 1, false)?; }
        Ok(())
    }
}
