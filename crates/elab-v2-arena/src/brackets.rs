//! A function that is called has its `()`, also with nothing in it, and a proof
//! or a field has none: `xs.len()`, but `h.symm` and `p.fst`. Both are read
//! either way, and what is written differently gets a [Warning].
use super::*;

/// How a function is called, as its declaration says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Called {
    /// `fn origin → Point` is a value, and `origin` is how to use it.
    Bare,
    /// `fn f(x: A)` or `fn f()`, with so many arguments.
    With(u16),
}

impl Called {
    pub fn of(ast: &s::Ast<'_>, h: &s::Header) -> Self {
        let count = h.params.iter().filter(|p| !p.kind.generic && matches!(p.kind.mode, Mode::Explicit | Mode::Mut)).count();
        if count == 0 && !ast.syntax.iter().any(|note| matches!(note, s::Surface::Brackets(name) if name.span == h.name.span)) { return Self::Bare }
        Self::With(count.min(usize::from(u16::MAX)) as u16)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Wrong { Missing, OnTheorem, OnValue, OnField }

impl Wrong {
    pub const ALL: [Self; 4] = [Self::Missing, Self::OnTheorem, Self::OnValue, Self::OnField];
}

/// A `()` that is missing or too much.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Warning {
    pub wrong: Wrong,
    /// What is called, as in `xs.len`, and the name in it.
    pub head: s::Span,
    pub name: s::Span,
    /// The `()`, or the place for it.
    pub brackets: s::Span,
}

impl Warning {
    /// The name, with a `()` that is too much.
    pub fn span(&self) -> s::Span { Span { start: self.name.start, end: self.brackets.end } }

    pub fn message(&self, source: &str) -> String {
        let text = |span: s::Span| &source[span.start as usize..span.end as usize];
        let (name, head) = (text(self.name), text(self.head));
        // Of a long chain, the end is enough.
        let head = if head.len() <= 60 && !head.contains('\n') { head.to_owned() }
            else { format!("….{}", &source[self.name.start as usize..self.head.end as usize]) };
        match self.wrong {
            Wrong::Missing => format!("`{name}` is a function: write `{head}()`"),
            Wrong::OnTheorem => format!("`{name}` is a theorem, and a proof isn't computed: write `{head}`"),
            Wrong::OnValue => format!("`{name}` is a value and takes nothing: write `{head}`"),
            Wrong::OnField => format!("`{name}` is a field: write `{head}`"),
        }
    }
}

impl Module {
    /// What was written differently since the last call, each place once.
    pub fn take_warnings(&mut self) -> Vec<Warning> {
        let mut found = std::mem::take(self.warnings.get_mut());
        found.sort_by_key(|w| (w.brackets.start, w.head.start));
        found.dedup_by_key(|w| w.brackets);
        found
    }
}

impl Elab<'_, '_> {
    /// Look at a call without arguments, `x.f`, `x.f()`, `f` or `f()`.
    pub(super) fn look_at_brackets(&mut self, head: Index, name: s::Span, id: u32, after_dot: bool, call: bool) {
        let called = self.module.called.get(&id).copied();
        let m = &*self.module;
        let theorem = called.is_none() && !m.observations.contains_key(&id) && !m.families.contains_key(&id) && m.built_by(id).is_none()
            && !matches!(m.definitions.get(id as usize), Some(Some(_)));
        if called.is_none() && !theorem { return }
        self.warn_brackets(head, name, called, after_dot, call)
    }

    /// The same for something that is no declaration yet. A theorem has no `called`.
    pub(super) fn warn_brackets(&mut self, head: Index, name: s::Span, called: Option<Called>, after_dot: bool, call: bool) {
        let wrong = match (called, call) {
            (None, true) => Wrong::OnTheorem,
            (Some(Called::Bare), true) => Wrong::OnValue,
            (Some(Called::With(n)), false) if n == u16::from(after_dot) => Wrong::Missing,
            _ => return,
        };
        self.warn(wrong, head, name)
    }

    pub(super) fn warn(&mut self, wrong: Wrong, head: Index, name: s::Span) {
        let head = self.ast[head].span;
        let after = self.ast.tokens.partition_point(|t| t.span.start < head.end);
        let mut next = self.ast.tokens[after..].iter().take(2);
        let pair = next.next().zip(next.next()).filter(|(a, b)| a.kind == s::Kind::LParen && b.kind == s::Kind::RParen);
        // Something that was made from another form has no place in the text.
        let brackets = match (wrong, pair) {
            (Wrong::Missing, None) => Span { start: head.end, end: head.end },
            (Wrong::Missing, _) | (_, None) => return,
            (_, Some((open, close))) => Span { start: open.span.start, end: close.span.end },
        };
        if name.start < head.start || name.end > head.end || name.start >= name.end { return }
        self.module.warnings.borrow_mut().push(Warning { wrong, head, name, brackets });
    }
}
