//! The info tree: what the elaborator knew at each source span, for an
//! editor (docs/elaborator/info-tree-design.md).
//!
//! Off unless a driver asks ([`Elaborator::set_info_tree`]); then three kinds
//! of fact are recorded as a declaration elaborates:
//!
//! - **Expected**: an expression checked against a type — the goal there,
//!   with the context it was checked in. A proof's statements are
//!   continuations (`rewrite h; rest` is `rewrite(h, rest)`, `rest` checked
//!   at the rewritten goal), so "the goal after this statement" is the
//!   expected type of the expression that follows it.
//! - **Inferred**: an expression's synthesized type, for hover.
//! - **Scope**: the context after a block statement, up to the block's end,
//!   so a cursor between two `let`s sees the first one's binding.
//!
//! Records are raw while the declaration elaborates — a context and a type,
//! never spelled — and live in the attempt (`attempt.rs`), so a speculative
//! probe takes them back with everything else it did, and a restarted
//! attempt starts with none. When the declaration finishes, success or
//! failure, its records are spelled through the same display the goal
//! reports use and handed to the driver's sink as [`InfoItem`]s. Spelling
//! then, not on demand, because a type may mention the declaration's goal
//! slots, which exist only until its attempt finishes.

use std::collections::HashMap;
use std::sync::Arc;

use heather_kernel::rc::Rc;
use heather_kernel::term::Type;
use heather_syntax::Span;

use crate::context::Cx;
use crate::Elaborator;

/// What an [`InfoItem`] says about its span.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InfoKind {
    /// The span was checked against `ty`, in `context`.
    Expected,
    /// The span synthesized `ty` (no context is kept).
    Inferred,
    /// From the span's start to its end the block's context is `context`
    /// (no type: the goal is the enclosing expected type's).
    Scope,
}

/// One spelled fact about a span of the module being elaborated. Byte
/// offsets, as every elaborator span.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InfoItem {
    pub kind: InfoKind,
    pub span: Span,
    pub ty: Option<String>,
    /// The names in scope and what each means, as a goal report lists them.
    /// Shared: most of a block's records are in one context.
    pub context: Arc<[(String, String)]>,
}

/// A record as elaboration makes it: nothing spelled yet.
#[derive(Clone)]
pub(crate) struct InfoRecord {
    kind: InfoKind,
    span: Span,
    cx: Rc<Cx>,
    ty: Option<Type>,
}

/// The info tree's view of the elaborator (the area pattern, `lib.rs`).
pub(crate) struct InfoTree<'e>(pub(crate) &'e Elaborator);

impl std::ops::Deref for InfoTree<'_> {
    type Target = Elaborator;
    fn deref(&self) -> &Elaborator {
        self.0
    }
}

impl InfoTree<'_> {
    /// Whether a driver asked for the info tree: one branch per record site
    /// when it did not.
    pub(crate) fn enabled(&self) -> bool {
        self.policy.info.is_some()
    }

    /// Record that `span` was checked against `expected` in `cx`.
    pub(crate) fn expected(&self, span: Span, cx: &Cx, expected: &Type) {
        self.record(InfoKind::Expected, span, cx, Some(expected));
    }

    /// Record that `span` synthesized `ty` in `cx`.
    pub(crate) fn inferred(&self, span: Span, cx: &Cx, ty: &Type) {
        self.record(InfoKind::Inferred, span, cx, Some(ty));
    }

    /// Record that from `from` to `to` a block's context is `cx`.
    pub(crate) fn scope(&self, from: usize, to: usize, cx: &Cx) {
        if from <= to {
            self.record(InfoKind::Scope, Span { start: from, end: to }, cx, None);
        }
    }

    fn record(&self, kind: InfoKind, span: Span, cx: &Cx, ty: Option<&Type>) {
        if !self.enabled() || span.start > span.end {
            return;
        }
        self.attempt.info.borrow_mut().push(InfoRecord {
            kind,
            span,
            cx: Rc::new(cx.clone()),
            ty: ty.cloned(),
        });
    }

    /// Spell the declaration's records and hand them to the sink. Called
    /// while its attempt still stands (its goal slots still exist).
    pub(crate) fn harvest(&self) {
        let Some(sink) = self.policy.info.as_ref() else { return };
        let records = std::mem::take(&mut *self.attempt.info.borrow_mut());
        if records.is_empty() {
            return;
        }
        // A hypothesis's line by the binder's allocation and the scope it is
        // spelled in: the contexts of one declaration share their spines, so
        // a binder is spelled once however many contexts list it.
        let mut lines: HashMap<(usize, usize, usize), String> = HashMap::new();
        let mut line = |cx: &Cx, ty: &Type| {
            let key = (cx.names.len(), cx.aliases.len(), ty as *const Type as usize);
            lines.entry(key).or_insert_with(|| self.display_type(cx, ty)).clone()
        };
        // Contexts by identity: the records of one block share their spine,
        // so each is spelled once. The `Rc<Cx>` of every record is alive
        // until the end of this call, so no address is reused meanwhile.
        let mut contexts: HashMap<ContextKey, Arc<[(String, String)]>> = HashMap::new();
        let empty: Arc<[(String, String)]> = Arc::from(Vec::new());
        let mut seen = std::collections::HashSet::new();
        let mut spelled_at: HashMap<(usize, usize), (ContextKey, &Type, String)> = HashMap::new();
        let mut items = Vec::with_capacity(records.len());
        for record in &records {
            // Most expressions check by inferring, so a span's expected and
            // synthesized types are usually one type in one context: spell
            // it once.
            let key = ContextKey::of(&record.cx);
            let ty = record.ty.as_ref().map(|ty| {
                let at = (record.span.start, record.span.end);
                if let Some((known_key, known_ty, spelled)) = spelled_at.get(&at)
                    && *known_key == key
                    && *known_ty == ty
                {
                    return String::clone(spelled);
                }
                let spelled = self.display_type(&record.cx, ty);
                spelled_at.insert(at, (key, ty, spelled.clone()));
                spelled
            });
            let context = match record.kind {
                InfoKind::Inferred => Arc::clone(&empty),
                InfoKind::Expected | InfoKind::Scope => Arc::clone(
                    contexts
                        .entry(ContextKey::of(&record.cx))
                        .or_insert_with(|| Arc::from(crate::goals::context_lines(&record.cx, true, &mut line))),
                ),
            };
            let item = InfoItem { kind: record.kind, span: record.span, ty, context };
            // An expression elaborated twice the same way (a retry, a
            // restatement through the same span) says the same thing once.
            if seen.insert((item.kind, item.span.start, item.span.end, item.ty.clone(), Arc::as_ptr(&item.context) as *const () as usize)) {
                items.push(item);
            }
        }
        sink.borrow_mut().extend(items);
    }
}

/// A context's identity: its length, its last binder's and last alias's
/// allocations. Two contexts that agree on these share their spines.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ContextKey {
    names: usize,
    aliases: usize,
    last_binder: usize,
    last_alias: usize,
}

impl ContextKey {
    fn of(cx: &Cx) -> Self {
        ContextKey {
            names: cx.names.len(),
            aliases: cx.aliases.len(),
            last_binder: cx.gamma.entries.last().map_or(0, |entry| Rc::as_ptr(&entry.ty) as usize),
            last_alias: cx.aliases.iter().last().map_or(0, |alias| Rc::as_ptr(alias) as usize),
        }
    }
}

/// The goal at a cursor: what [`goal_at`] answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GoalAt<'a> {
    /// The checked expression the goal belongs to.
    pub span: Span,
    pub goal: &'a str,
    pub context: &'a [(String, String)],
}

/// The goal at byte `pos` of a module: the expected type of the innermost
/// checked expression around it, in the context of the latest block
/// statement inside that expression before `pos`, if any, else the
/// expression's own. A span contains both of its ends, so a cursor just
/// after an expression is still in it.
pub fn goal_at(items: &[InfoItem], pos: usize) -> Option<GoalAt<'_>> {
    let contains = |span: Span| span.start <= pos && pos <= span.end;
    let expected = items
        .iter()
        .filter(|item| item.kind == InfoKind::Expected && contains(item.span))
        // Innermost; among equal spans the first recorded, which is the
        // type as the source states it, before any restatement.
        .min_by_key(|item| item.span.end - item.span.start)?;
    let scope = items
        .iter()
        .filter(|item| {
            item.kind == InfoKind::Scope
                && contains(item.span)
                && expected.span.start <= item.span.start
                && item.span.end <= expected.span.end
        })
        // The statement nearest before the cursor; among equal starts the
        // innermost block.
        .max_by_key(|item| (item.span.start, std::cmp::Reverse(item.span.end)));
    Some(GoalAt {
        span: expected.span,
        goal: expected.ty.as_deref()?,
        context: &scope.unwrap_or(expected).context[..],
    })
}

/// The type at a cursor: what [`type_at`] answers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TypeAt<'a> {
    /// The innermost expression around the cursor that has a type.
    pub span: Span,
    /// Its synthesized type, where it was inferred.
    pub inferred: Option<&'a str>,
    /// The type it was checked against, where it was checked.
    pub expected: Option<&'a str>,
}

/// The type of the innermost expression at byte `pos`, for hover.
pub fn type_at(items: &[InfoItem], pos: usize) -> Option<TypeAt<'_>> {
    let typed = |item: &&InfoItem| matches!(item.kind, InfoKind::Inferred | InfoKind::Expected);
    let innermost = items
        .iter()
        .filter(typed)
        .filter(|item| item.span.start <= pos && pos <= item.span.end)
        .min_by_key(|item| item.span.end - item.span.start)?
        .span;
    let first = |kind: InfoKind| {
        items
            .iter()
            .find(|item| item.kind == kind && item.span == innermost)
            .and_then(|item| item.ty.as_deref())
    };
    Some(TypeAt { span: innermost, inferred: first(InfoKind::Inferred), expected: first(InfoKind::Expected) })
}
