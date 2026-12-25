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
pub enum Wrong {
    Missing, OnTheorem, OnValue, OnField,
    /// `T::f(x, y)` can be `x.f(y)`, or `(x).f(y)`, or it can't. Only looked for while [RECEIVERS] is set.
    Receiver, ReceiverInBrackets, NoReceiver,
    /// A call. In `name` is which function it is by [CALLED], and which argument stands before the dot, from 1.
    /// Only while [CALLED] is there.
    Call,
}

/// For `scripts/respell`: the module and the name of each function that something calls, with its number. The numbers
/// are those of one run, so nothing that was checked before says them. It is deleted with the pass.
pub static CALLED: std::sync::OnceLock<std::sync::Mutex<HashMap<String, u32>>> = std::sync::OnceLock::new();

/// For `scripts/respell`: look for calls that can have their first argument before a dot. It is deleted with the pass.
pub static RECEIVERS: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

impl Wrong {
    pub const ALL: [Self; 8] = [Self::Missing, Self::OnTheorem, Self::OnValue, Self::OnField, Self::Receiver, Self::ReceiverInBrackets, Self::NoReceiver, Self::Call];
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
            Wrong::Receiver | Wrong::ReceiverInBrackets => format!("`{head}` can follow a dot"),
            Wrong::NoReceiver => format!("`{head}` can't follow a dot here"),
            Wrong::Call => format!("`{head}` is called"),
        }
    }
}

impl Module {
    /// What was written differently since the last call, each place once.
    pub fn take_warnings(&mut self) -> Vec<Warning> {
        let mut found = std::mem::take(self.warnings.get_mut());
        found.sort_by_key(|w| (w.brackets.start, w.brackets.end, w.head.start, w.wrong != Wrong::NoReceiver));
        found.dedup_by_key(|w| w.brackets);
        found
    }
}

impl Elab<'_, '_> {
    /// Look at a call without arguments, `x.f`, `x.f()`, `f` or `f()`.
    pub(super) fn look_at_brackets(&mut self, head: Index, name: s::Span, id: u32, after_dot: bool, call: bool) {
        let called = self.module.called.get(&id).copied();
        let m = &self.module;
        let theorem = called.is_none() && !m.observations.contains_key(&id) && !m.families.contains_key(&id) && m.built_by(id).is_none()
            && !matches!(m.definitions.get(id as usize), Some(Some(_)));
        if called.is_none() && !theorem { return }
        self.warn_brackets(head, name, called, after_dot, call)
    }

    /// Note which function a call means, and which of its arguments stands before the dot.
    #[cold]
    pub(super) fn note_call(&mut self, head: Index, id: u32, dot: Option<usize>) {
        let (Some(called), Some(module), Some(name)) = (CALLED.get(), self.module.origin(id), self.module.declared_name(id)) else { return };
        let mut called = called.lock().unwrap();
        let next = called.len() as u32;
        let n = *called.entry(format!("{module}\t{name}")).or_insert(next);
        let head = self.ast[head].span;
        self.module.warnings.borrow_mut().push(Warning { wrong: Wrong::Call, head, name: Span { start: n, end: dot.map_or(0, |slot| slot as u32 + 1) }, brackets: head });
    }

    /// Whether `T::f(x, …)` is what `x.f(…)` would be.
    #[cold]
    pub(super) fn look_for_receiver(&mut self, h: Index, p: &[s::Name], id: u32, args: &[s::Node<s::Arg>], d: usize) {
        let function = matches!(self.module.called.get(&id), Some(Called::With(_)));
        if self.looking || !function || args.iter().any(|a| a.kind.name.is_some()) || self.module.operator_named(id).is_some() { return }
        // `&mut x` is lent before a dot as well.
        let (mut x, whole) = (args[0].kind.value, self.ast[args[0].kind.value].span);
        if let X::Call(f, inner) = &self.ast[x].kind && let [inner] = &inner[..] && self.unbound(*f, "RefMut") {
            x = inner.kind.value;
            if !matches!(self.ast[x].kind, X::Path(_) | X::Project(..)) { return }
        } else if self.module.lends.contains_key(&id) {
            // `T::f(x)` gives the new `x` with the answer, and `x.f()` changes `x`.
            return
        }
        let span = self.ast[x].span;
        let brackets = match &self.ast[x].kind {
            X::Path(_) | X::Project(..) | X::Group(_) | X::Str(_) => false,
            // `a ++ b` is a call too.
            X::Call(f, _) => self.ast[*f].span.start != span.start,
            X::Binary(op, ..) => !matches!(op, s::Binary::Arrow),
            _ => return,
        };
        let (Some(name), field) = (p.last(), self.ast[p[p.len() - 1].kind]) else { return };
        self.looking = true;
        let same = self.peeked(|el| {
            let (v, written) = el.before_dot(x, d)?;
            if el.named_part(v, written, field, d)?.is_some() { return Ok(false) }
            // `BitVec::toNat(a - b)` expects a `Bits(64)`, and `a - b` alone can be a `Linear`, which is
            // another name for it. Then the `-` in the term says `Linear`.
            if brackets {
                let named = el.a.beta(written)?;
                let ty = el.a.whnf(el.module, written, d)?;
                if el.a.head_of(named) != el.a.head_of(ty) { return Ok(false) }
            }
            if let Some(found) = el.named_method(written, field, d)? { return Ok(found.id == id && found.slot == 0) }
            let ty = el.a.whnf(el.module, written, d)?;
            let (owner, receiver) = match el.a.head_of(ty) {
                Global(owner, _) if let Some(f) = el.module.families.get(&owner) => {
                    if !f.parents.is_empty() || f.projections.iter().any(|p| p == field) { return Ok(false) }
                    (f.owner.clone(), Some(owner))
                }
                Nat => ("Nat".to_owned(), None),
                _ => return Ok(false),
            };
            if el.a.part_names(el.module, written)?.is_some() { return Ok(false) }
            let key = format!("{owner}::{field}");
            if el.being_defined(&key).is_some() || el.module.method(receiver, &key) != Some(id) { return Ok(false) }
            let slot = receiver.and_then(|owner| el.module.receiver_slot(id, owner)).unwrap_or(0);
            Ok(slot == 0 && el.a.unsolved(v)? == 0 && el.a.unsolved(written)? == 0)
        });
        self.looking = false;
        let wrong = match same { Ok(true) if brackets => Wrong::ReceiverInBrackets, Ok(true) => Wrong::Receiver, _ => Wrong::NoReceiver };
        let head = self.ast[h].span;
        let end = args.get(1).map_or(whole.end, |next| next.span.start);
        self.module.warnings.borrow_mut().push(Warning { wrong, head: Span { start: head.start, end: name.span.end }, name: span, brackets: Span { start: head.start, end } });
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
