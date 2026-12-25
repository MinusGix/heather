//! What an editor shows at a place in a declaration: the types that parts of it
//! were checked against, the types that were found for them, and what is in
//! scope between the statements of a block.
//!
//! Nothing is recorded unless [`Module::set_recording_info`] asks for it. Then
//! `Elab` keeps terms of its arena, `undoing` forgets those of a failed attempt,
//! and `run_and_harvest` prints them before the arena is reset, also if the
//! declaration failed.
use super::*;
use std::collections::BTreeSet;

/// What an [`InfoItem`] says about its source span.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum InfoKind {
    /// The span was checked against `ty` in `context` (the proof goal here).
    Expected,
    /// The span synthesized `ty` (for hover).
    Inferred,
    /// From `span.start` to `span.end` the block's context is `context`
    /// (between statements; combines with the enclosing `Expected` goal).
    Scope,
    /// The name after a dot is this method, or a field of this type. `ty` is
    /// what the declaration is called.
    Member(u32),
}

/// One spelled fact about a UTF-8 byte span of the declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InfoItem {
    pub kind: InfoKind,
    pub span: s::Span,
    pub ty: Option<String>,
    /// Hypotheses and local lets in scope (`(name, type)`), in source order.
    pub context: Vec<(String, String)>,
}

/// The goal at a cursor, returned by [`goal_at`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalAt<'a> {
    pub span: s::Span,
    pub goal: &'a str,
    pub context: &'a [(String, String)],
}

/// The type at a cursor, returned by [`type_at`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAt<'a> {
    pub span: s::Span,
    pub inferred: Option<&'a str>,
    pub expected: Option<&'a str>,
}

/// An item whose terms are not printed yet.
pub(super) struct RawNote {
    kind: InfoKind,
    span: s::Span,
    ty: Option<E>,
    ctx: Vec<(Option<SymId>, E)>,
    lets: Vec<(Option<SymId>, usize, E, E)>,
    /// What the loops around this place are called by, and what they keep.
    around: (Vec<(usize, SymId)>, Vec<kept::Known>),
}

impl Elab<'_, '_> {
    #[cold]
    pub(super) fn note_expected(&mut self, span: s::Span, expected: E) {
        if span.start > span.end {
            return;
        }
        self.notes.push(RawNote {
            kind: InfoKind::Expected,
            span,
            ty: Some(expected),
            ctx: self.ctx.clone(),
            lets: self.lets.clone(),
            around: (self.starts.clone(), self.kept_at.clone()),
        });
    }

    #[cold]
    pub(super) fn note_inferred(&mut self, span: s::Span, ty: E) {
        if span.start > span.end {
            return;
        }
        self.notes.push(RawNote {
            kind: InfoKind::Inferred,
            span,
            ty: Some(ty),
            ctx: self.ctx.clone(),
            lets: Vec::new(),
            around: (self.starts.clone(), Vec::new()),
        });
    }

    #[cold]
    pub(super) fn note_scope(&mut self, from: u32, to: u32) {
        if from > to {
            return;
        }
        self.notes.push(RawNote {
            kind: InfoKind::Scope,
            span: s::Span { start: from, end: to },
            ty: None,
            ctx: self.ctx.clone(),
            lets: self.lets.clone(),
            around: (self.starts.clone(), self.kept_at.clone()),
        });
    }

    #[cold]
    pub(super) fn note_member(&mut self, span: s::Span, id: u32) {
        self.notes.push(RawNote { kind: InfoKind::Member(id), span, ty: None, ctx: Vec::new(), lets: Vec::new(), around: Default::default() });
    }

    /// Record parameter types on their header names and the full Pi-closed
    /// declaration type on `h.name.span`.
    #[cold]
    pub(super) fn note_header(&mut self, h: &s::Header, ret_ty: E) {
        let count = h.params.len().min(self.ctx.len());
        for (i, p) in h.params.iter().take(count).enumerate() {
            self.notes.push(RawNote {
                kind: InfoKind::Inferred,
                span: p.kind.name.span,
                ty: Some(self.ctx[i].1),
                ctx: self.ctx[..i].to_vec(),
                lets: Vec::new(),
                around: Default::default(),
            });
        }
        // Build the full Pi-closed type in an aside so recording never mutates
        // solver arena nodes or spends declaration fuel.
        let aside = self.a.aside();
        let mut full = ret_ty;
        let mut ok = true;
        for &(_, dom) in self.ctx.iter().rev() {
            match self.a.put(Pi(dom, full)) {
                Ok(pi) => full = pi,
                Err(_) => {
                    ok = false;
                    break;
                }
            }
        }
        let spelled = ok.then(|| {
            let saved_ctx = std::mem::take(self.ctx);
            let s = self.format_local(full, 0);
            *self.ctx = saved_ctx;
            s
        });
        self.a.end_aside(aside);
        if let Some(ty) = spelled {
            self.module.push_info_item(InfoItem {
                kind: InfoKind::Inferred,
                span: h.name.span,
                ty: Some(ty),
                context: Vec::new(),
            });
        }
    }

    /// Spell all raw notes recorded during this declaration before the arena
    /// is reset. Uses `begin_aside`/`end_aside` inside `format_local` so it
    /// never mutates the arena or affects whether the declaration checks.
    #[cold]
    pub(super) fn harvest_info(&mut self) {
        let notes = std::mem::take(&mut self.notes);
        if notes.is_empty() {
            return;
        }
        let saved_ctx = std::mem::take(self.ctx);
        let saved_lets = std::mem::take(&mut self.lets);
        let saved_around = (std::mem::take(&mut self.starts), std::mem::take(&mut self.kept_at));
        #[allow(clippy::type_complexity)]
        let mut seen: BTreeSet<(InfoKind, u32, u32, Option<String>, Vec<(String, String)>)> =
            BTreeSet::new();
        let mut items = Vec::with_capacity(notes.len());
        for note in notes {
            *self.ctx = note.ctx;
            self.lets = note.lets;
            (self.starts, self.kept_at) = note.around;
            let ty = match note.kind {
                InfoKind::Member(id) => Some(self.module.global_name(id)),
                _ => note.ty.map(|t| {
                    let t = self.a.beta(t).unwrap_or(t);
                    self.format_local(t, self.ctx.len())
                }),
            };
            let context = match note.kind {
                InfoKind::Inferred | InfoKind::Member(_) => Vec::new(),
                InfoKind::Expected | InfoKind::Scope => {
                    let goal_ref = ty.as_deref().unwrap_or("");
                    self.format_context_entries(goal_ref)
                }
            };
            let key = (note.kind, note.span.start, note.span.end, ty.clone(), context.clone());
            if seen.insert(key) {
                items.push(InfoItem {
                    kind: note.kind,
                    span: note.span,
                    ty,
                    context,
                });
            }
        }
        *self.ctx = saved_ctx;
        self.lets = saved_lets;
        (self.starts, self.kept_at) = saved_around;
        self.module.extend_info(items);
    }
    /// Run `f` and harvest recorded info items on both `Ok` and `Err` before
    /// returning so `Elab`'s borrows end cleanly without `Drop`.
    pub(super) fn run_and_harvest<T>(&mut self, f: impl FnOnce(&mut Self) -> Result<T>) -> Result<T> {
        let res = f(self);
        if self.module.record_info && !self.notes.is_empty() {
            self.harvest_info();
        }
        res
    }
}

/// The goal at UTF-8 byte offset `pos`: the expected type of the innermost
/// checked expression around `pos`, in the context of the latest block
/// statement inside that expression before `pos`, if any.
pub fn goal_at(items: &[InfoItem], pos: u32) -> Option<GoalAt<'_>> {
    let contains = |span: s::Span| span.start <= pos && pos <= span.end;
    let expected = items
        .iter()
        .filter(|item| item.kind == InfoKind::Expected && contains(item.span))
        // Innermost; among equal spans keep the first recorded (the type as the
        // source states it before any restatement).
        .min_by_key(|item| item.span.end - item.span.start)?;
    let scope = items
        .iter()
        .filter(|item| {
            item.kind == InfoKind::Scope
                && contains(item.span)
                && expected.span.start <= item.span.start
                && item.span.end <= expected.span.end
        })
        .max_by_key(|item| (item.span.start, std::cmp::Reverse(item.span.end)));
    Some(GoalAt {
        span: expected.span,
        goal: expected.ty.as_deref()?,
        context: &scope.unwrap_or(expected).context[..],
    })
}

/// What the member at UTF-8 byte offset `pos` is, or whose field, and the name
/// of that.
pub fn member_at(items: &[InfoItem], pos: u32) -> Option<(u32, &str)> {
    items.iter().find_map(|item| match item.kind {
        InfoKind::Member(id) if item.span.start <= pos && pos <= item.span.end => Some((id, item.ty.as_deref()?)),
        _ => None,
    })
}

/// The type of the innermost expression at UTF-8 byte offset `pos`, for hover.
pub fn type_at(items: &[InfoItem], pos: u32) -> Option<TypeAt<'_>> {
    let innermost = items
        .iter()
        .filter(|item| matches!(item.kind, InfoKind::Inferred | InfoKind::Expected))
        .filter(|item| item.span.start <= pos && pos <= item.span.end)
        .min_by_key(|item| item.span.end - item.span.start)?
        .span;
    let first = |kind: InfoKind| {
        items
            .iter()
            .find(|item| item.kind == kind && item.span == innermost)
            .and_then(|item| item.ty.as_deref())
    };
    Some(TypeAt {
        span: innermost,
        inferred: first(InfoKind::Inferred),
        expected: first(InfoKind::Expected),
    })
}
