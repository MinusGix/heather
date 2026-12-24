//! The type of `let mut i = 0`, where only what is done with `i` later tells it.
//!
//! It is read as a `Nat` first. When a use needs another type that has numbers,
//! such as `i < n` with `n: u64`, the declaration is elaborated again with that
//! type for the binding. Each binding changes at most once, by its first such use.
use super::*;
use std::collections::BTreeMap;

/// Says that a binding got another type. Nobody sees it.
pub(super) const CHANGED: &str = "a number got another type";

/// A number that was bound without a type.
pub(super) struct Guess {
    name: SymId,
    /// The binding that decides. None for a name with a type of its own.
    from: Option<(s::StmtId, usize)>,
}

/// The types that uses gave to bindings, each in the context of its binding.
pub(super) type Guesses = BTreeMap<u32, k::Expr>;

impl Elab<'_, '_> {
    /// What an earlier attempt found out about this binding.
    pub(super) fn guessed_type(&mut self, stmt: s::StmtId, d: usize) -> Result<Option<E>> {
        // Or what the call above it says.
        if let Some(&(_, (t, depth))) = self.below.iter().rev().find(|b| b.0 == stmt) { return self.a.shift(t, (self.ctx.len() - depth) as u32).map(Some) }
        let Some(t) = self.module.guesses.borrow().get(&stmt.0).cloned() else { return Ok(None) };
        self.a.proof(self.module, &t, &mut Default::default(), d).map(Some)
    }

    /// Note what decides the type of a new name with this value.
    pub(super) fn note_guess(&mut self, stmt: s::StmtId, name: SymId, typed: bool, value: Index) {
        let from = if typed { None } else if self.only_numbers(value) { Some((stmt, self.ctx.len())) } else { self.guess_of(value) };
        if from.is_some() || !self.guessed.is_empty() { self.guessed.push(Guess { name, from }) }
    }

    /// The binding that gave this expression its type, if that was a guess.
    pub(super) fn guess_of(&self, i: Index) -> Option<(s::StmtId, usize)> {
        if self.guessed.is_empty() { return None }
        match &self.ast[i].kind {
            X::Group(x) | X::Unary(s::Unary::Neg, x) => self.guess_of(*x),
            X::Path(p) if let [n] = p.as_slice() => {
                self.visible(n.kind)?;
                self.guessed.iter().rev().find(|g| g.name == n.kind)?.from
            }
            _ => {
                let (count, a, b) = self.number_operator(i)?;
                self.guess_of(a).or_else(|| if count { None } else { self.guess_of(b) })
            }
        }
    }

    /// Stop if this expression has its type from a guess, and `t` is another
    /// type that has numbers.
    pub(super) fn reconsider(&mut self, i: Index, t: E, d: usize) -> Result<()> {
        if t == E::NAT { return Ok(()) }
        let Some((stmt, depth)) = self.guess_of(i) else { return Ok(()) };
        let mut t = self.a.zonk(t)?;
        if self.a.unsolved(t)? != 0 || self.is_nat(t, d)? || !self.has_numbers(t)? { return Ok(()) }
        for _ in depth..self.ctx.len() {
            if self.a.depends_on(t, 0, d)? { return Ok(()) }
            t = self.a.sub(t, E::NAT)?;
        }
        let t = self.kernel_term(t)?;
        self.module.guesses.borrow_mut().insert(stmt.0, t);
        Err(Box::new(Error { resource: true, ..CHANGED.into() }))
    }

    /// The new value of a variable whose type is a guess, where the value has a
    /// type of its own.
    pub(super) fn telling(&mut self, lhs: Index, rhs: Index, d: usize) -> Result<Option<E>> {
        if self.guess_of(lhs).is_none() || self.only_numbers(rhs) || self.guess_of(rhs).is_some()
            || !(matches!(self.ast[rhs].kind, X::Path(_) | X::Call(..)) || self.element(rhs).is_some()) { return Ok(None) }
        let Ok((x, t)) = self.tried(|el| el.infer(rhs, d))? else { return Ok(None) };
        self.reconsider(lhs, t, d)?;
        self.a.attempt(self.module, t, E::NAT, true).map_err(|e| e.at(self.ast[rhs].span))?;
        Ok(Some(x))
    }
}

impl Module {
    /// Elaborate a declaration, again for each number that turns out to have
    /// another type.
    pub(super) fn item_guessing(&mut self, ast: &s::Ast<'_>, root: s::DeclId, accept: &mut impl FnMut(Checked), scratch: &mut Scratch) -> Result<()> {
        loop {
            let known = self.guesses.borrow().len();
            match self.item_once(ast, root, accept, scratch) {
                Err(e) if e.message == CHANGED && self.guesses.borrow().len() > known => {}
                result => return result,
            }
        }
    }
}
