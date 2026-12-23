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
            if i == j && self.try_arguments(module, x, y, d)? { return Ok(None); }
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
        Ok(Some((x, y)))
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
        let most = if self.proving { TRIAL / 64 } else { TRIAL };
        let limit = if self.trying { self.levels.fuel } else { (self.levels.fuel / 8).min(most) };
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
        let ((Global(_, l), Global(_, r)) | (Rec(_, l), Rec(_, r))) = (f, g) else { return Err("type mismatch".into()) };
        ensure(xs.len() == ys.len(), "type mismatch")?;
        self.levels.agree(l, r)?;
        for (x, y) in xs.into_iter().zip(ys) { self.compare(module, x, y, d + 1, false)?; }
        Ok(())
    }

    /// The same for a step on the way. If it fails, nothing has changed.
    pub(super) fn agree_by_arguments(&mut self, module: &Module, x: E, y: E, d: usize, defer: bool) -> Result<bool> {
        if self.unsolved(x)? + self.unsolved(y)? == 0 { return Ok(false) }
        if self.call(module, x)?.is_none() && self.call(module, y)?.is_none() && !self.same_match(x, y) { return Ok(false) }
        let mark = self.mark();
        let open = self.open_count();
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
        if matches!(result, Ok(true)) && self.open_count() <= open {
            module.guessed.set(true);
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
        if self.same_match(x, y) { return self.same_parts(module, x, y, d, defer) }
        let first = if self.unsolved(x)? != 0 { self.call(module, x)? } else { None };
        let ((i, x), y) = match first {
            Some(call) => (call, y),
            None if self.unsolved(y)? != 0 && let Some(call) = self.call(module, y)? => (call, x),
            None => return Ok(false),
        };
        let y = self.expose(module, y, &|k| k == i, d + 1)?;
        if !matches!(self.head_args(y).0, Global(j, _) if j == i) { return Ok(false) }
        self.same_parts(module, x, y, d, defer)
    }

    /// Whether both sides match on a value of one type.
    fn same_match(&self, x: E, y: E) -> bool {
        matches!((self.head_args(x).0, self.head_args(y).0), (Rec(i, _), Rec(j, _)) if i == j)
    }

    fn same_parts(&mut self, module: &Module, x: E, y: E, d: usize, defer: bool) -> Result<bool> {
        let ((f, xs), (g, ys)) = (self.head_args(x), self.head_args(y));
        let ((Global(_, l), Global(_, r)) | (Rec(_, l), Rec(_, r))) = (f, g) else { return Ok(false) };
        if xs.len() != ys.len() { return Ok(false) }
        for i in 0..self.levels.args(l).len() {
            let (l, r) = (self.levels.args(l)[i], self.levels.args(r)[i]);
            self.levels.unify(l, r)?;
        }
        for (x, y) in xs.into_iter().zip(ys) { self.compare(module, x, y, d + 1, defer)?; }
        Ok(true)
    }
}
