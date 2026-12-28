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
    /// The name after a dot (or a struct literal/pattern/corec/designation
    /// field name) is this method, or a field of this type. `ty` is what the
    /// declaration is called.
    Member(u32),
    /// A resolved global declaration reference (path, constructor, type, class
    /// bound, register/designation/corec target). `ty` is what the declaration
    /// is called.
    Global(u32),
    /// A local binder definition site (`span` is the binder name's span).
    LocalDef,
    /// A reference to the local variable bound at `start..end`.
    LocalRef { start: u32, end: u32 },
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
        if !self.module.record_types || span.start > span.end {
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
        if !self.module.record_types || span.start > span.end {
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
        if !self.module.record_types || from > to {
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
        if span.start >= span.end {
            return;
        }
        self.notes.push(RawNote { kind: InfoKind::Member(id), span, ty: None, ctx: Vec::new(), lets: Vec::new(), around: Default::default() });
    }

    #[cold]
    pub(super) fn note_global(&mut self, span: s::Span, id: u32) {
        if span.start >= span.end {
            return;
        }
        self.notes.push(RawNote { kind: InfoKind::Global(id), span, ty: None, ctx: Vec::new(), lets: Vec::new(), around: Default::default() });
    }

    /// Record a resolved global path `path -> id`. When `path` has a qualifying
    /// prefix that itself resolves to a different declaration (e.g. `Option` in
    /// `Option::Some` or `Point` in `Point::dist`), record the owner too.
    #[cold]
    pub(super) fn note_path_global(&mut self, path: &[s::Name], id: u32) {
        let (Some(first), Some(last)) = (path.first(), path.last()) else {
            return;
        };
        let full = s::Span { start: first.span.start, end: last.span.end };
        self.note_global(full, id);
        if path.len() >= 2 {
            let prefix = &path[..path.len() - 1];
            let owner_name = prefix.iter().map(|n| self.ast[n.kind]).collect::<Vec<_>>().join("::");
            if let Some(owner_id) = self.module.lookup(&owner_name) && owner_id != id {
                let owner_span = s::Span { start: first.span.start, end: prefix.last().unwrap().span.end };
                self.note_global(owner_span, owner_id);
            }
        }
    }

    #[cold]
    pub(super) fn note_local_def(&mut self, span: s::Span) {
        if span.start >= span.end {
            return;
        }
        self.notes.push(RawNote { kind: InfoKind::LocalDef, span, ty: None, ctx: Vec::new(), lets: Vec::new(), around: Default::default() });
    }

    #[cold]
    pub(super) fn note_local_ref(&mut self, span: s::Span, def: s::Span) {
        if span.start >= span.end || def.start >= def.end || span == def {
            return;
        }
        self.notes.push(RawNote {
            kind: InfoKind::LocalRef { start: def.start, end: def.end },
            span,
            ty: None,
            ctx: Vec::new(),
            lets: Vec::new(),
            around: Default::default(),
        });
    }

    /// Remember the source span of a `ctx` binder at `pos` and emit `LocalDef`.
    #[cold]
    pub(super) fn bind_ctx_span(&mut self, pos: usize, sym: SymId, span: s::Span) {
        if span.start >= span.end || self.ast[sym] == "_" || self.ast[sym].starts_with('$') {
            return;
        }
        self.ctx_spans.push((pos, sym, span));
        self.note_local_def(span);
    }

    /// Remember the source span of a `ctx` binder at `pos` without emitting
    /// `LocalDef` (e.g. a struct field referenced by a later field's type).
    #[cold]
    pub(super) fn bind_ctx_span_silent(&mut self, pos: usize, sym: SymId, span: s::Span) {
        if span.start >= span.end || self.ast[sym] == "_" || self.ast[sym].starts_with('$') {
            return;
        }
        self.ctx_spans.push((pos, sym, span));
    }

    /// Remember the source span of a `lets` binding at `id`, optionally emitting `LocalDef`.
    #[cold]
    pub(super) fn bind_let_span(&mut self, id: usize, sym: SymId, span: s::Span, is_def: bool) {
        if span.start >= span.end || self.ast[sym] == "_" || self.ast[sym].starts_with('$') {
            return;
        }
        self.let_spans.push((id, sym, span));
        if is_def {
            self.note_local_def(span);
        }
    }

    #[cold]
    pub(super) fn lookup_ctx_span(&self, pos: usize, sym: SymId) -> Option<s::Span> {
        self.ctx_spans.iter().rev().find_map(|&(d, s, sp)| (d == pos && s == sym).then_some(sp))
    }

    #[cold]
    pub(super) fn lookup_let_span(&self, id: usize, sym: SymId) -> Option<s::Span> {
        self.let_spans.iter().rev().find_map(|&(idx, s, sp)| (idx == id && s == sym).then_some(sp))
    }

    #[cold]
    pub(super) fn note_ctx_ref(&mut self, span: s::Span, pos: usize, sym: SymId) {
        if let Some(def) = self.lookup_ctx_span(pos, sym) {
            self.note_local_ref(span, def);
        }
    }

    #[cold]
    pub(super) fn note_let_ref(&mut self, span: s::Span, id: usize, sym: SymId) {
        if let Some(def) = self.lookup_let_span(id, sym) {
            self.note_local_ref(span, def);
        }
    }

    #[cold]
    pub(super) fn inherit_ctx_span(&mut self, from_pos: usize, to_pos: usize, sym: SymId) {
        if let Some(sp) = self.lookup_ctx_span(from_pos, sym) {
            self.ctx_spans.push((to_pos, sym, sp));
        }
    }

    #[cold]
    pub(super) fn inherit_let_span(&mut self, from_id: usize, to_id: usize, sym: SymId) {
        if let Some(sp) = self.lookup_let_span(from_id, sym) {
            self.let_spans.push((to_id, sym, sp));
        }
    }

    #[cold]
    pub(super) fn inherit_ctx_to_let(&mut self, from_pos: usize, to_id: usize, sym: SymId) {
        if let Some(sp) = self.lookup_ctx_span(from_pos, sym) {
            self.let_spans.push((to_id, sym, sp));
        }
    }

    /// Record parameter types on their header names and the full Pi-closed
    /// declaration type on `h.name.span`.
    #[cold]
    pub(super) fn note_header(&mut self, h: &s::Header, ret_ty: E) {
        if !self.module.record_types {
            return;
        }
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
    /// is reset. Uses `aside`/`end_aside` inside `format_local` so it never
    /// mutates the arena or affects whether the declaration checks.
    #[cold]
    pub(super) fn harvest_info(&mut self) {
        let notes = std::mem::take(&mut self.notes);
        if notes.is_empty() {
            return;
        }
        if !self.module.record_types {
            let mut seen: BTreeSet<(InfoKind, u32, u32)> = BTreeSet::new();
            let mut items = Vec::with_capacity(notes.len());
            for note in notes {
                let ty = match note.kind {
                    InfoKind::Member(id) | InfoKind::Global(id) => Some(self.module.global_name(id)),
                    InfoKind::LocalDef | InfoKind::LocalRef { .. } => None,
                    _ => continue,
                };
                if seen.insert((note.kind, note.span.start, note.span.end)) {
                    items.push(InfoItem {
                        kind: note.kind,
                        span: note.span,
                        ty,
                        context: Vec::new(),
                    });
                }
            }
            self.module.extend_info(items);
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
                InfoKind::Member(id) | InfoKind::Global(id) => Some(self.module.global_name(id)),
                InfoKind::LocalDef | InfoKind::LocalRef { .. } => None,
                _ => note.ty.map(|t| self.format_local(t, self.ctx.len())),
            };
            let context = match note.kind {
                InfoKind::Inferred
                | InfoKind::Member(_)
                | InfoKind::Global(_)
                | InfoKind::LocalDef
                | InfoKind::LocalRef { .. } => Vec::new(),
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
    member_info_at(items, pos).map(|(id, name, _)| (id, name))
}

/// Innermost [`InfoKind::Member`] covering `pos`, with its declaration slot,
/// name, and exact source span.
pub fn member_info_at(items: &[InfoItem], pos: u32) -> Option<(u32, &str, s::Span)> {
    items
        .iter()
        .filter_map(|item| match item.kind {
            InfoKind::Member(id) if item.span.start <= pos && pos <= item.span.end => {
                Some((id, item.ty.as_deref()?, item.span))
            }
            _ => None,
        })
        .min_by_key(|(_, _, span)| span.end - span.start)
}

/// Innermost [`InfoKind::Global`] covering `pos`, with its declaration slot,
/// name, and exact source span.
pub fn global_at(items: &[InfoItem], pos: u32) -> Option<(u32, &str, s::Span)> {
    items
        .iter()
        .filter_map(|item| match item.kind {
            InfoKind::Global(id) if item.span.start <= pos && pos <= item.span.end => {
                Some((id, item.ty.as_deref()?, item.span))
            }
            _ => None,
        })
        .min_by_key(|(_, _, span)| span.end - span.start)
}

/// The local binder definition span for the local variable or binder at `pos`.
pub fn local_def_at(items: &[InfoItem], pos: u32) -> Option<s::Span> {
    if let Some(def) = items
        .iter()
        .filter_map(|item| match item.kind {
            InfoKind::LocalRef { start, end } if item.span.start <= pos && pos <= item.span.end => {
                Some((item.span.end - item.span.start, s::Span { start, end }))
            }
            _ => None,
        })
        .min_by_key(|(len, _)| *len)
        .map(|(_, def)| def)
    {
        return Some(def);
    }
    items
        .iter()
        .filter(|item| item.kind == InfoKind::LocalDef && item.span.start <= pos && pos <= item.span.end)
        .min_by_key(|item| item.span.end - item.span.start)
        .map(|item| item.span)
}

/// All exact spans referring to the local binder defined at `def`, sorted and
/// deduplicated.
pub fn local_occurrences(items: &[InfoItem], def: s::Span, include_declaration: bool) -> Vec<s::Span> {
    let mut spans = Vec::new();
    let mut saw_any = false;
    for item in items {
        match item.kind {
            InfoKind::LocalDef if item.span == def => {
                saw_any = true;
            }
            InfoKind::LocalRef { start, end } if start == def.start && end == def.end => {
                saw_any = true;
                spans.push(item.span);
            }
            _ => {}
        }
    }
    if include_declaration && saw_any {
        spans.push(def);
    }
    spans.sort_by_key(|sp| (sp.start, sp.end));
    spans.dedup();
    spans
}

impl Module {
    #[cold]
    pub(super) fn push_global_info(&self, span: s::Span, id: u32) {
        if span.start >= span.end {
            return;
        }
        self.push_info_item(InfoItem {
            kind: InfoKind::Global(id),
            span,
            ty: Some(self.global_name(id)),
            context: Vec::new(),
        });
    }

    #[cold]
    pub(super) fn push_member_info(&self, span: s::Span, id: u32) {
        if span.start >= span.end {
            return;
        }
        self.push_info_item(InfoItem {
            kind: InfoKind::Member(id),
            span,
            ty: Some(self.global_name(id)),
            context: Vec::new(),
        });
    }

    #[cold]
    pub(super) fn push_path_global_info(&self, ast: &s::Ast<'_>, path: &[s::Name], id: u32) {
        let (Some(first), Some(last)) = (path.first(), path.last()) else {
            return;
        };
        let full = s::Span { start: first.span.start, end: last.span.end };
        self.push_global_info(full, id);
        if path.len() >= 2 {
            let prefix = &path[..path.len() - 1];
            let owner_name = prefix.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
            if let Some(owner_id) = self.lookup(&owner_name) && owner_id != id {
                let owner_span = s::Span { start: first.span.start, end: prefix.last().unwrap().span.end };
                self.push_global_info(owner_span, owner_id);
            }
        }
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    fn check_with_info(src: &str) -> (Module, Vec<InfoItem>) {
        let mut ast = s::parse_file(src);
        assert!(ast.errors.is_empty(), "parse errors: {:?}", ast.errors);
        ast.splice_sections();
        let mut module = Module::default();
        module.set_recording_info(true);
        module.extend(&ast).expect("source should elaborate");
        let items = module.take_info();
        (module, items)
    }

    fn nth_offset(src: &str, needle: &str, nth: usize) -> u32 {
        src.match_indices(needle)
            .nth(nth)
            .unwrap_or_else(|| panic!("could not find occurrence {nth} of `{needle}` in:\n{src}"))
            .0 as u32
    }

    fn span_of(src: &str, needle: &str, nth: usize) -> s::Span {
        let start = nth_offset(src, needle, nth);
        s::Span { start, end: start + needle.len() as u32 }
    }

    #[test]
    fn recording_off_emits_nothing() {
        let ast = s::parse_file("fn id(x: Nat) -> Nat { x }\n");
        let mut module = Module::default();
        module.extend(&ast).unwrap();
        assert!(module.take_info().is_empty());
    }

    #[test]
    fn records_globals_qualified_paths_constructors_and_dot_members() {
        let src = "\
inductive Maybe<A> { Nothing, Just(val: A) }
struct Point { x: Nat, y: Nat }
fn Point::get_x(self: Point) -> Nat { self.x }
fn use_all(p: Point) -> Maybe<Nat> {
    let a := p.x;
    let b := p.get_x();
    let q := Point { x: a, y: b };
    let r := Maybe::Just(q.x);
    match r {
        Maybe::Nothing => Nothing,
        Maybe::Just(v) => Just(v),
    }
}
";
        let (module, items) = check_with_info(src);

        // `p.x` records Member(Point) on `x`
        let px_off = nth_offset(src, "p.x", 0) + 2;
        let (id, name, sp) = member_info_at(&items, px_off).expect("member at p.x");
        assert_eq!(name, "Point");
        assert_eq!(id, module.lookup("Point").unwrap());
        assert_eq!(&src[sp], "x");

        // `p.get_x()` records Member(Point::get_x) on `get_x`
        let pget_off = nth_offset(src, "p.get_x", 0) + 2;
        let (id, name, sp) = member_info_at(&items, pget_off).expect("member at p.get_x");
        assert_eq!(name, "Point::get_x");
        assert_eq!(id, module.lookup("Point::get_x").unwrap());
        assert_eq!(&src[sp], "get_x");

        // Struct literal `Point { x: a, y: b }` records Global(Point) on `Point` and Member(Point) on `x` and `y`
        let lit_off = nth_offset(src, "Point { x: a, y: b }", 0);
        let (id, name, _) = global_at(&items, lit_off).expect("global at Point literal");
        assert_eq!(name, "Point");
        assert_eq!(id, module.lookup("Point").unwrap());

        let lit_x = lit_off + "Point { ".len() as u32;
        let (_, name, sp) = member_info_at(&items, lit_x).expect("member at struct literal field x");
        assert_eq!(name, "Point");
        assert_eq!(&src[sp], "x");

        // Qualified constructor `Maybe::Just` records Global(Maybe) on `Maybe` and Global(Just) on `Maybe::Just`
        let qjust_off = nth_offset(src, "Maybe::Just(q.x)", 0);
        let (owner_id, owner_name, _) = global_at(&items, qjust_off).expect("global at Maybe prefix");
        assert_eq!(owner_name, "Maybe");
        assert_eq!(owner_id, module.lookup("Maybe").unwrap());

        let (_, ctor_name, _) = global_at(&items, qjust_off + "Maybe::".len() as u32).expect("global at Just");
        assert_eq!(ctor_name, "Just");

        // Pattern constructors `Maybe::Nothing` and `Maybe::Just(v)` and checking-position `Nothing` / `Just(v)`
        let pat_just = nth_offset(src, "Maybe::Just(v)", 0);
        let (_, name, _) = global_at(&items, pat_just + "Maybe::".len() as u32).expect("pattern ctor Just");
        assert_eq!(name, "Just");
        let (_, owner_name, _) = global_at(&items, pat_just).expect("pattern ctor owner Maybe");
        assert_eq!(owner_name, "Maybe");

        let ret_just = nth_offset(src, "Just(v)", 1);
        let (_, name, _) = global_at(&items, ret_just).expect("checking-position ctor Just");
        assert_eq!(name, "Just");
    }

    #[test]
    fn records_exact_local_shadowing_and_dot_field_non_collision() {
        let src = "\
struct Boxed { x: Nat }
fn shadow(b: Boxed, x: Nat) -> Nat {
    let inner := {
        let x := b.x;
        x
    };
    x + inner
}
";
        let (_, items) = check_with_info(src);
        let param_x = span_of(src, "x: Nat", 1);
        let param_x_span = s::Span { start: param_x.start, end: param_x.start + 1 };
        let let_x_pos = nth_offset(src, "let x := b.x", 0) + 4;
        let let_x_span = s::Span { start: let_x_pos, end: let_x_pos + 1 };

        // `b.x` is a Member, NOT a local ref to `x`.
        let bx_pos = nth_offset(src, "b.x", 0) + 2;
        assert!(local_def_at(&items, bx_pos).is_none(), "b.x must not be a local ref");
        assert!(member_info_at(&items, bx_pos).is_some(), "b.x must be a member");

        // Outer `x` occurrences: param `x` + `x` in `x + inner` ONLY.
        let outer_use = nth_offset(src, "x + inner", 0);
        assert_eq!(local_def_at(&items, outer_use), Some(param_x_span));
        let outer_occ = local_occurrences(&items, param_x_span, true);
        assert_eq!(
            outer_occ,
            vec![param_x_span, s::Span { start: outer_use, end: outer_use + 1 }],
            "outer x occurrences must exclude shadowed inner x and b.x"
        );

        // Inner `x` occurrences: `let x` + tail `x` ONLY.
        let inner_use = nth_offset(src, "        x\n", 0) + 8;
        assert_eq!(local_def_at(&items, inner_use), Some(let_x_span));
        let inner_occ = local_occurrences(&items, let_x_span, true);
        assert_eq!(
            inner_occ,
            vec![let_x_span, s::Span { start: inner_use, end: inner_use + 1 }],
            "inner x occurrences must exclude outer x and b.x"
        );
    }

    #[test]
    fn records_binders_in_quantifiers_structs_inductives_and_sections() {
        let src = "\
struct PairBox<A> { first: A, second: A }
inductive Wrap<T> { Mk(inner: T) }
theorem forall_test(h: ∀ n: Nat, n == n): ∀ m: Nat, m == m {
    λ m => h(m)
}
namespace Sec<K> {
    fn keep(v: K) -> K { v }
}
";
        let (_, items) = check_with_info(src);

        // `struct PairBox<A> { first: A, ... }`
        let a_def_pos = nth_offset(src, "<A>", 0) + 1;
        let a_def = s::Span { start: a_def_pos, end: a_def_pos + 1 };
        let a_use = nth_offset(src, "first: A", 0) + "first: ".len() as u32;
        assert_eq!(local_def_at(&items, a_use), Some(a_def));

        // `inductive Wrap<T> { Mk(inner: T) }`
        let t_def_pos = nth_offset(src, "<T>", 0) + 1;
        let t_def = s::Span { start: t_def_pos, end: t_def_pos + 1 };
        let t_use = nth_offset(src, "inner: T", 0) + "inner: ".len() as u32;
        assert_eq!(local_def_at(&items, t_use), Some(t_def));

        // `∀ n: Nat, n == n` inside parameter `h`'s type
        let n_def_pos = nth_offset(src, "∀ n: Nat", 0) + "∀ ".len() as u32;
        let n_def = s::Span { start: n_def_pos, end: n_def_pos + 1 };
        let n_use = nth_offset(src, "n == n", 0);
        assert_eq!(local_def_at(&items, n_use), Some(n_def));

        // `∀ m: Nat, m == m` in return type
        let m_def_pos = nth_offset(src, "∀ m: Nat", 0) + "∀ ".len() as u32;
        let m_def = s::Span { start: m_def_pos, end: m_def_pos + 1 };
        let m_use = nth_offset(src, "m == m", 0);
        assert_eq!(local_def_at(&items, m_use), Some(m_def));

        // `namespace Sec<K> { fn keep(v: K) -> K { v } }`
        let k_def_pos = nth_offset(src, "<K>", 0) + 1;
        let k_def = s::Span { start: k_def_pos, end: k_def_pos + 1 };
        let k_use = nth_offset(src, "v: K", 0) + "v: ".len() as u32;
        assert_eq!(local_def_at(&items, k_use), Some(k_def));
    }

    #[test]
    fn records_register_designation_and_corec() {
        let src = "\
class MyAdd(A: Sort) { plus: A -> A -> A }
designation + := MyAdd::plus;
coinductive Stream(A: Sort) { head: A, tail: Stream(A) }
fn const_stream(n: Nat) -> Stream(Nat) {
    corec Stream n {
        head => λ (s: Nat) => s,
        tail => λ (s: Nat) => s,
    }
}
theorem tr(x: Nat): x == x { Refl() }
register native tr;
";
        let (module, items) = check_with_info(src);

        // `designation + := MyAdd::plus;`
        let desig_off = nth_offset(src, "MyAdd::plus", 0);
        let (_, name, _) = global_at(&items, desig_off).expect("global at MyAdd in designation");
        assert_eq!(name, "MyAdd");
        let (_, name, sp) = member_info_at(&items, desig_off + "MyAdd::".len() as u32).expect("member at plus");
        assert_eq!(name, "MyAdd");
        assert_eq!(&src[sp], "plus");

        // `corec Stream n { head => ..., tail => ... }`
        let corec_off = nth_offset(src, "corec Stream", 0) + "corec ".len() as u32;
        let (id, name, _) = global_at(&items, corec_off).expect("global at corec Stream");
        assert_eq!(name, "Stream");
        assert_eq!(id, module.lookup("Stream").unwrap());
        let head_off = nth_offset(src, "head =>", 0);
        let (_, name, sp) = member_info_at(&items, head_off).expect("member at corec head");
        assert_eq!(name, "Stream");
        assert_eq!(&src[sp], "head");

        // `register native tr;`
        let reg_off = nth_offset(src, "register native tr", 0) + "register native ".len() as u32;
        let (_, name, _) = global_at(&items, reg_off).expect("global at register target tr");
        assert_eq!(name, "tr");
    }

    #[test]
    fn records_exists_have_match_eq_and_if_capture_binders() {
        let src = "\
inductive Bool { false, true }
inductive Exists<A>(P: A -> Sort) { intro(w: A, pf: P(w)) }
theorem exists_and_have: ∃ n: Nat, n == n {
    have h: 0 == 0 := Refl();
    intro(0, h)
}
theorem match_eq_and_if(b: Bool): b == b {
    match hb: b {
        false => {
            have r: b == false := hb;
            Refl()
        },
        true => if hc: b { Refl() } else { Refl() },
    }
}
";
        let (_, items) = check_with_info(src);

        // `∃ n: Nat, n == n`
        let n_def_pos = nth_offset(src, "∃ n: Nat", 0) + "∃ ".len() as u32;
        let n_def = s::Span { start: n_def_pos, end: n_def_pos + 1 };
        let n_use = nth_offset(src, "n == n", 0);
        assert_eq!(local_def_at(&items, n_use), Some(n_def));

        // `have h: 0 == 0 := Refl(); intro(0, h)`
        let h_def_pos = nth_offset(src, "have h:", 0) + "have ".len() as u32;
        let h_def = s::Span { start: h_def_pos, end: h_def_pos + 1 };
        let h_use = nth_offset(src, "intro(0, h)", 0) + "intro(0, ".len() as u32;
        assert_eq!(local_def_at(&items, h_use), Some(h_def));

        // `match hb: b { false => { have r: b == false := hb; ... } }`
        let hb_def_pos = nth_offset(src, "match hb:", 0) + "match ".len() as u32;
        let hb_def = s::Span { start: hb_def_pos, end: hb_def_pos + 2 };
        let hb_use = nth_offset(src, ":= hb;", 0) + ":= ".len() as u32;
        assert_eq!(local_def_at(&items, hb_use), Some(hb_def));

        // `if hc: b`
        let hc_def_pos = nth_offset(src, "if hc:", 0) + "if ".len() as u32;
        let hc_def = s::Span { start: hc_def_pos, end: hc_def_pos + 2 };
        assert_eq!(local_def_at(&items, hc_def_pos), Some(hc_def));
    }
}
