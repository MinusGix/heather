//! Expected-type member completions (`textDocument/completion`) built on the
//! info tree and Wave F4 expected-type member resolution.
//!
//! Supports three completion contexts:
//! 1. Qualified type namespace `TypeName::[prefix]` — constructors and all
//!    `TypeName::member` declarations.
//! 2. Receiver dot access `expr.[prefix]` — record/class fields and methods of
//!    `expr`'s type.
//! 3. Expected-type checking position — constructors and `Owner::member`
//!    declarations for the expected type's nominal head (from the innermost or
//!    immediately preceding `InfoItem`, with a syntactic fallback when the
//!    half-typed buffer fails to parse).

use std::collections::BTreeMap;

use heather_elab::{
    InfoItem, InfoKind, canonical_module_name, surface_module_name,
};
use heather_syntax::{
    ClassDecl, CtorDecl, Decl, ExprKind, File, InductiveDecl, Item, Ty, TyKind, Visibility,
    parse_file,
};
use serde_json::{Value, json};

use crate::{Checked, floor_char_boundary};

// LSP CompletionItemKind constants.
const KIND_METHOD: u8 = 2;
const KIND_FUNCTION: u8 = 3;
const KIND_CONSTRUCTOR: u8 = 4;
const KIND_FIELD: u8 = 5;

/// One completion candidate belonging to a nominal type's namespace.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct MemberEntry {
    pub(crate) name: String,
    pub(crate) kind: u8,
    pub(crate) detail: String,
    pub(crate) is_ctor: bool,
    pub(crate) is_field: bool,
    pub(crate) is_method: bool,
}

/// Deterministic catalog of constructors, fields, and `Type::member`
/// declarations keyed by nominal type head (`"Option"`, `"List"`, `"Foo"`, …).
#[derive(Clone, Default, Debug)]
pub(crate) struct MemberCatalog {
    /// `type_head -> (member_name -> MemberEntry)`.
    /// `BTreeMap` ensures 100% deterministic iteration and deduplication.
    by_type: BTreeMap<String, BTreeMap<String, MemberEntry>>,
}

impl MemberCatalog {
    /// Seed built-in kernel types (`Nat`, `Fin`) and the built-in prelude.
    pub(crate) fn with_prelude() -> Self {
        let mut catalog = Self::default();
        catalog.insert_entry(
            "Nat",
            MemberEntry {
                name: "Zero".into(),
                kind: KIND_CONSTRUCTOR,
                detail: "ctor Zero: Nat (builtin)".into(),
                is_ctor: true,
                is_field: false,
                is_method: false,
            },
        );
        catalog.insert_entry(
            "Nat",
            MemberEntry {
                name: "Succ".into(),
                kind: KIND_CONSTRUCTOR,
                detail: "ctor Succ(n: Nat): Nat (builtin)".into(),
                is_ctor: true,
                is_field: false,
                is_method: false,
            },
        );
        catalog.insert_entry(
            "Fin",
            MemberEntry {
                name: "FZ".into(),
                kind: KIND_CONSTRUCTOR,
                detail: "ctor FZ: Fin(Succ(n)) (builtin)".into(),
                is_ctor: true,
                is_field: false,
                is_method: false,
            },
        );
        catalog.insert_entry(
            "Fin",
            MemberEntry {
                name: "FS".into(),
                kind: KIND_CONSTRUCTOR,
                detail: "ctor FS(k: Fin(n)): Fin(Succ(n)) (builtin)".into(),
                is_ctor: true,
                is_field: false,
                is_method: false,
            },
        );
        if let Ok(file) = parse_file(heather_elab::PRELUDE) {
            catalog.index_file("prelude", heather_elab::PRELUDE, &file, true, "");
        }
        catalog
    }

    /// Build a catalog for all imported modules (plus built-ins and prelude),
    /// filtering out private items and cross-package `pkg` items.
    pub(crate) fn for_imports(imports: &[(String, String)], current_package: &str) -> Self {
        let mut catalog = Self::with_prelude();
        for (module, src) in imports {
            if let Ok(file) = parse_file(src) {
                catalog.index_file(module, src, &file, false, current_package);
            }
        }
        catalog
    }

    /// Index all visible constructors, record/class fields, and `T::member`
    /// declarations from a parsed `File`.
    pub(crate) fn index_file(
        &mut self,
        module: &str,
        src: &str,
        file: &File,
        is_current_module: bool,
        current_package: &str,
    ) {
        let canon = canonical_module_name(module);
        let origin = surface_module_name(&canon);
        let same_package = is_current_module || package_of(&canon) == current_package;

        for item in &file.items {
            if !is_visible(item.visibility(), is_current_module, same_package) {
                continue;
            }
            match item {
                Item::Inductive(ind) => self.index_inductive(ind, src, &origin),
                Item::PrefixedRecord(prefixed) => self.index_inductive(&prefixed.record, src, &origin),
                Item::Class(class) => self.index_class(class, src, &origin),
                Item::Decl(decl) => self.index_decl(decl, src, &origin),
                Item::Prefixed(prefixed) => self.index_decl(&prefixed.decl, src, &origin),
                _ => {}
            }
        }
    }

    /// Overlay `other` (e.g. current buffer declarations) onto `self`.
    pub(crate) fn merge(&mut self, other: &MemberCatalog) {
        for (ty, entries) in &other.by_type {
            let bucket = self.by_type.entry(ty.clone()).or_default();
            for (name, entry) in entries {
                bucket.insert(name.clone(), entry.clone());
            }
        }
    }

    fn insert_entry(&mut self, ty_head: &str, entry: MemberEntry) {
        self.by_type
            .entry(ty_head.to_string())
            .or_default()
            .insert(entry.name.clone(), entry);
    }

    fn index_inductive(&mut self, ind: &InductiveDecl, src: &str, origin: &str) {
        let owner = &ind.name;
        if ind.is_record {
            if let Some(ctor) = ind.ctors.first() {
                let fields_summary: Vec<String> = ctor
                    .fields
                    .iter()
                    .filter_map(|f| {
                        let name = f.name.as_deref()?;
                        let ty_str = snippet_compact(src, f.ty.span.start, f.ty.span.end);
                        let detail = if ty_str.is_empty() {
                            format!("field of {owner} ({origin})")
                        } else {
                            format!("{name}: {ty_str} ({origin})")
                        };
                        self.insert_entry(
                            owner,
                            MemberEntry {
                                name: name.to_string(),
                                kind: KIND_FIELD,
                                detail,
                                is_ctor: false,
                                is_field: true,
                                is_method: false,
                            },
                        );
                        Some(if ty_str.is_empty() {
                            name.to_string()
                        } else {
                            format!("{name}: {ty_str}")
                        })
                    })
                    .collect();
                let detail = if fields_summary.is_empty() {
                    format!("record {owner} ({origin})")
                } else {
                    format!("record {owner} {{ {} }} ({origin})", fields_summary.join(", "))
                };
                self.insert_entry(
                    owner,
                    MemberEntry {
                        name: owner.clone(),
                        kind: KIND_CONSTRUCTOR,
                        detail,
                        is_ctor: true,
                        is_field: false,
                        is_method: false,
                    },
                );
            }
            return;
        }
        for ctor in &ind.ctors {
            let detail = format_ctor_detail(owner, ctor, src, origin);
            self.insert_entry(
                owner,
                MemberEntry {
                    name: ctor.name.clone(),
                    kind: KIND_CONSTRUCTOR,
                    detail,
                    is_ctor: true,
                    is_field: false,
                    is_method: false,
                },
            );
        }
    }

    fn index_class(&mut self, class: &ClassDecl, src: &str, origin: &str) {
        let owner = &class.name;
        for field in &class.fields {
            let Some(name) = field.name.as_deref() else { continue };
            let ty_str = snippet_compact(src, field.ty.span.start, field.ty.span.end);
            let detail = if ty_str.is_empty() {
                format!("field of {owner} ({origin})")
            } else {
                format!("{name}: {ty_str} ({origin})")
            };
            self.insert_entry(
                owner,
                MemberEntry {
                    name: name.to_string(),
                    kind: KIND_FIELD,
                    detail,
                    is_ctor: false,
                    is_field: true,
                    is_method: false,
                },
            );
        }
        self.insert_entry(
            owner,
            MemberEntry {
                name: owner.clone(),
                kind: KIND_CONSTRUCTOR,
                detail: format!("class {owner} ({origin})"),
                is_ctor: true,
                is_field: false,
                is_method: false,
            },
        );
    }

    fn index_decl(&mut self, decl: &Decl, src: &str, origin: &str) {
        let Some((owner, member)) = decl.name.split_once("::") else { return };
        if member.is_empty() || member.contains("::") || member.starts_with('#') {
            return;
        }
        let has_self = decl.params.iter().any(|p| p.is_self);
        let first_explicit_matches = decl
            .params
            .iter()
            .find(|p| !p.implicit)
            .and_then(|p| ty_ast_head(&p.ty))
            .is_some_and(|head| head == owner);
        let is_method = has_self || first_explicit_matches;
        let kind = if is_method { KIND_METHOD } else { KIND_FUNCTION };
        let sig = format_decl_signature(decl, src);
        let detail = format!("{sig} ({origin})");
        self.insert_entry(
            owner,
            MemberEntry {
                name: member.to_string(),
                kind,
                detail,
                is_ctor: false,
                is_field: false,
                is_method,
            },
        );
    }
}

/// The enclosing package root of a canonical module name (`"regex"` for both
/// `"regex"` and `"regex/dfa"`, `"nat"` for `"nat"`).
pub(crate) fn package_of(canonical: &str) -> &str {
    canonical.split('/').next().unwrap_or(canonical)
}

fn is_visible(vis: Visibility, is_current_module: bool, same_package: bool) -> bool {
    match vis {
        Visibility::Public => true,
        Visibility::Package => same_package,
        Visibility::Private => is_current_module,
    }
}

fn format_ctor_detail(owner: &str, ctor: &CtorDecl, src: &str, origin: &str) -> String {
    let raw = snippet_compact(src, ctor.span.start, ctor.span.end);
    if !raw.is_empty() && raw.len() <= 100 {
        format!("{raw}: {owner} ({origin})")
    } else if ctor.fields.is_empty() {
        format!("{} : {owner} ({origin})", ctor.name)
    } else {
        format!("{}(…): {owner} ({origin})", ctor.name)
    }
}

fn format_decl_signature(decl: &Decl, src: &str) -> String {
    let end = decl.result.span.end.min(decl.span.end);
    let raw = snippet_compact(src, decl.span.start, end);
    if !raw.is_empty() && raw.len() <= 140 {
        return raw;
    }
    let kw = if decl.value {
        "def"
    } else {
        match decl.kind {
            heather_syntax::DeclKind::Fn => "fn",
            heather_syntax::DeclKind::Theorem => "theorem",
            heather_syntax::DeclKind::Axiom => "axiom",
        }
    };
    format!("{kw} {}", decl.name)
}

fn snippet_compact(src: &str, start: usize, end: usize) -> String {
    if start >= end || end > src.len() || !src.is_char_boundary(start) || !src.is_char_boundary(end) {
        return String::new();
    }
    let mut out = String::new();
    let mut prev_space = false;
    for ch in src[start..end].trim().chars() {
        if ch.is_whitespace() {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
        } else {
            out.push(ch);
            prev_space = false;
        }
    }
    out
}

fn ty_ast_head(ty: &Ty) -> Option<&str> {
    match &ty.kind {
        TyKind::Nat => Some("Nat"),
        TyKind::Vec { .. } => Some("Vec"),
        TyKind::Fin(_) => Some("Fin"),
        TyKind::Squash(_) => Some("Squash"),
        TyKind::Named { name, .. } => Some(name.rsplit("::").next().unwrap_or(name)),
        TyKind::OfExpr(expr) => expr_ast_head(expr),
        _ => None,
    }
}

fn expr_ast_head(expr: &heather_syntax::Expr) -> Option<&str> {
    match &expr.kind {
        ExprKind::Var(name) => Some(name.rsplit("::").next().unwrap_or(name)),
        ExprKind::App { head, .. } | ExprKind::TyApp { head, .. } => expr_ast_head(head),
        _ => None,
    }
}

/// Answer `textDocument/completion` at byte `at` of `live_text`.
pub(crate) fn complete(
    live_text: &str,
    checked: Option<&Checked>,
    fallback_members: Option<&MemberCatalog>,
    at: usize,
) -> Vec<Value> {
    let catalog = checked
        .map(|c| &c.members)
        .or(fallback_members);
    let Some(catalog) = catalog else {
        return Vec::new();
    };
    let at = floor_char_boundary(live_text, at.min(live_text.len()));
    let before = &live_text[..at];

    let (raw_prefix_start, raw_prefix) = trailing_ident(before);
    // Do not treat goal holes (`?`, `?h`) or wildcard `_` as a name filter.
    let is_hole_or_wild = raw_prefix == "_"
        || before[..raw_prefix_start].ends_with('?');
    let (prefix_start, prefix) = if is_hole_or_wild {
        let start = if before[..raw_prefix_start].ends_with('?') {
            raw_prefix_start - 1
        } else {
            raw_prefix_start
        };
        (start, "")
    } else {
        (raw_prefix_start, raw_prefix)
    };

    let before_prefix = before[..prefix_start].trim_end_matches([' ', '\t']);

    // Case 1: Qualified namespace `TypeName::[prefix]`.
    if let Some(before_colons) = before_prefix.strip_suffix("::") {
        let (_, qual) = trailing_ident(before_colons.trim_end_matches([' ', '\t']));
        if qual.is_empty() {
            return Vec::new();
        }
        return collect_items(catalog, qual, prefix, Mode::Namespace);
    }

    // Case 2: Receiver dot access `expr.[prefix]` (but not `..` ranges).
    if before_prefix.ends_with('.') && !before_prefix.ends_with("..") {
        let dot_pos = before_prefix.len() - 1;
        let receiver_text = before_prefix[..dot_pos].trim_end_matches([' ', '\t']);
        let Some(ty_head) = receiver_type_head(live_text, receiver_text, dot_pos, checked, at) else {
            return Vec::new();
        };
        return collect_items(catalog, &ty_head, prefix, Mode::Dot);
    }

    // Case 3: Expected-type checking position.
    let expected = expected_type_at(live_text, checked, at);
    let Some(expected) = expected else {
        return Vec::new();
    };
    let Some(ty_head) = expected_type_head(&expected) else {
        return Vec::new();
    };
    collect_items(catalog, &ty_head, prefix, Mode::Checking)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    /// `TypeName::` — constructors and type-owned members (no record fields).
    Namespace,
    /// `expr.` — record/class fields and methods (no constructors or non-method fns).
    Dot,
    /// Checking position (F4) — constructors and type-owned members (unqualified).
    Checking,
}

fn collect_items(catalog: &MemberCatalog, ty_head: &str, prefix: &str, mode: Mode) -> Vec<Value> {
    let Some(entries) = catalog.by_type.get(ty_head) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    let mut matched_exact = Vec::new();
    let mut matched_ci = Vec::new();
    let prefix_lower = prefix.to_lowercase();

    for entry in entries.values() {
        let eligible = match mode {
            Mode::Namespace => !entry.is_field && !(entry.is_ctor && entry.name == ty_head),
            Mode::Checking => !entry.is_field,
            Mode::Dot => entry.is_field || entry.is_method,
        };
        if !eligible {
            continue;
        }
        if prefix.is_empty() || entry.name.starts_with(prefix) {
            matched_exact.push(entry);
        } else if entry.name.to_lowercase().starts_with(&prefix_lower) {
            matched_ci.push(entry);
        }
    }

    let chosen = if !matched_exact.is_empty() { matched_exact } else { matched_ci };
    for entry in chosen {
        out.push(json!({
            "label": entry.name,
            "kind": entry.kind,
            "detail": entry.detail,
            "insertText": entry.name
        }));
    }
    out
}

fn receiver_type_head(
    live_text: &str,
    receiver_text: &str,
    dot_pos: usize,
    checked: Option<&Checked>,
    at: usize,
) -> Option<String> {
    // 1. Info tree synthesized/expected type at the receiver expression.
    if let Some(checked) = checked
        && checked.text == live_text
        && !checked.info.is_empty()
    {
        let probe = dot_pos.saturating_sub(1);
        if let Some(typed) = heather_elab::type_at(&checked.info, probe) {
            if let Some(ty) = typed.inferred.or(typed.expected)
                && let Some(head) = expected_type_head(ty)
            {
                return Some(head);
            }
        }
    }
    // 2. Local variable name lookup in goal context or enclosing declaration params/lets.
    let (_, var_name) = trailing_ident(receiver_text);
    if var_name.is_empty() {
        return None;
    }
    if let Some(checked) = checked
        && checked.text == live_text
        && let Some(goal) = goal_at_or_before(&checked.info, &checked.text, at)
    {
        for (name, ty) in goal.context.iter().rev() {
            if name == var_name
                && let Some(head) = expected_type_head(ty)
            {
                return Some(head);
            }
        }
    }
    let ty = syntactic_local_type(live_text, at, var_name)?;
    expected_type_head(&ty)
}

fn expected_type_at(live_text: &str, checked: Option<&Checked>, at: usize) -> Option<String> {
    if let Some(checked) = checked
        && checked.text == live_text
        && !checked.info.is_empty()
        && let Some(item) = expected_info_at_or_before(&checked.info, &checked.text, at)
        && let Some(ty) = &item.ty
    {
        return Some(ty.clone());
    }
    enclosing_expected_type(live_text, at)
}

/// Innermost `InfoKind::Expected` covering `at`, or immediately preceding `at`
/// within the same block (not across a closing `}`).
fn expected_info_at_or_before<'a>(
    items: &'a [InfoItem],
    source: &str,
    at: usize,
) -> Option<&'a InfoItem> {
    let covering = items
        .iter()
        .filter(|item| item.kind == InfoKind::Expected && item.span.start <= at && at <= item.span.end)
        .min_by_key(|item| item.span.end - item.span.start);
    if covering.is_some() {
        return covering;
    }
    let at = floor_char_boundary(source, at.min(source.len()));
    items
        .iter()
        .filter(|item| {
            item.kind == InfoKind::Expected
                && item.span.end <= at
                && item.span.end <= source.len()
                && source.is_char_boundary(item.span.end)
                && !source[item.span.end..at].contains('}')
        })
        .max_by_key(|item| (item.span.end, std::cmp::Reverse(item.span.end - item.span.start)))
}

fn goal_at_or_before<'a>(
    items: &'a [InfoItem],
    source: &str,
    at: usize,
) -> Option<&'a InfoItem> {
    if let Some(item) = expected_info_at_or_before(items, source, at) {
        return Some(item);
    }
    let at = floor_char_boundary(source, at.min(source.len()));
    items
        .iter()
        .filter(|item| {
            item.kind == InfoKind::Scope
                && item.span.start <= at
                && item.span.end <= source.len()
                && !source[item.span.end.min(at)..at].contains('}')
        })
        .max_by_key(|item| item.span.start)
}

/// Extract the nominal type head from a spelled Heather type string, peeling
/// leading quantifiers and function arrows as Wave F4 does.
///
/// Examples:
/// - `"Option<Nat>"` -> `Some("Option")`
/// - `"option::Option<Nat>"` -> `Some("Option")`
/// - `"(n: Nat) -> Le(n, n)"` -> `Some("Le")`
/// - `"∀ n: Nat, Le(n, n)"` -> `Some("Le")`
/// - `"[Nat; 2]"` -> `Some("Vec")`
/// - `"∥n = n∥"` -> `Some("Squash")`
/// - `"x = y"` -> `None`
pub(crate) fn expected_type_head(raw: &str) -> Option<String> {
    let mut s = raw.trim();
    loop {
        if s.is_empty() {
            return None;
        }
        // Strip balanced outer parentheses `(T)`.
        if let Some(inner) = strip_outer_parens(s) {
            s = inner.trim();
            continue;
        }
        // Peel leading `∀ ..., body` or `forall ..., body`.
        if let Some(rest) = s.strip_prefix('∀').or_else(|| strip_keyword(s, "forall")) {
            if let Some(comma) = find_top_level_char(rest, ',') {
                s = rest[comma + 1..].trim();
                continue;
            }
        }
        // Peel leading function arrow `A -> B` or `A → B`.
        if let Some(after_arrow) = split_first_top_level_arrow(s) {
            s = after_arrow.trim();
            continue;
        }
        break;
    }

    // Length-indexed vector `[T; n]`.
    if s.starts_with('[') && s.ends_with(']') && find_top_level_char(&s[1..s.len() - 1], ';').is_some() {
        return Some("Vec".to_string());
    }
    // Propositional truncation `∥P∥`.
    if is_single_squash(s) {
        return Some("Squash".to_string());
    }
    // Equality `a = b` has no nominal constructor/member owner in this surface.
    if has_top_level_eq(s) {
        return None;
    }

    // Leading path `pkg::Mod::Type` or `Type`.
    let path = leading_path(s);
    if path.is_empty() {
        return None;
    }
    let leaf = path.rsplit("::").next().unwrap_or(path);
    (!leaf.is_empty()).then(|| leaf.to_string())
}

fn strip_outer_parens(s: &str) -> Option<&str> {
    if !s.starts_with('(') || !s.ends_with(')') {
        return None;
    }
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return (idx + 1 == s.len()).then(|| &s[1..s.len() - 1]);
                }
            }
            _ => {}
        }
    }
    None
}

fn strip_keyword<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(kw)?;
    let next = rest.chars().next()?;
    (!is_ident_char(next)).then_some(rest)
}

fn is_single_squash(s: &str) -> bool {
    if !s.starts_with('∥') || !s.ends_with('∥') || s.len() <= '∥'.len_utf8() {
        return false;
    }
    let mut inside = false;
    for (idx, ch) in s.char_indices() {
        if ch == '∥' {
            inside = !inside;
            if !inside {
                return idx + ch.len_utf8() == s.len();
            }
        }
    }
    false
}

fn find_top_level_char(s: &str, needle: char) -> Option<usize> {
    let mut paren = 0usize;
    let mut angle = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut squash = false;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        if paren == 0 && angle == 0 && bracket == 0 && brace == 0 && !squash && ch == needle {
            return Some(idx);
        }
        match ch {
            '∥' => squash = !squash,
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            '{' => brace += 1,
            '}' => brace = brace.saturating_sub(1),
            '<' => angle += 1,
            '>' => {
                // Ignore `>` that is part of `->`.
                if idx == 0 || bytes[idx - 1] != b'-' {
                    angle = angle.saturating_sub(1);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_first_top_level_arrow(s: &str) -> Option<&str> {
    let mut paren = 0usize;
    let mut angle = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut squash = false;
    let bytes = s.as_bytes();
    let mut iter = s.char_indices().peekable();
    while let Some((idx, ch)) = iter.next() {
        if paren == 0 && angle == 0 && bracket == 0 && brace == 0 && !squash {
            if ch == '→' {
                return Some(&s[idx + ch.len_utf8()..]);
            }
            if ch == '-' && bytes.get(idx + 1) == Some(&b'>') {
                return Some(&s[idx + 2..]);
            }
        }
        match ch {
            '∥' => squash = !squash,
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            '{' => brace += 1,
            '}' => brace = brace.saturating_sub(1),
            '<' => angle += 1,
            '>' => {
                if idx == 0 || bytes[idx - 1] != b'-' {
                    angle = angle.saturating_sub(1);
                }
            }
            _ => {}
        }
    }
    None
}

fn has_top_level_eq(s: &str) -> bool {
    let mut paren = 0usize;
    let mut angle = 0usize;
    let mut bracket = 0usize;
    let mut brace = 0usize;
    let mut squash = false;
    let bytes = s.as_bytes();
    for (idx, ch) in s.char_indices() {
        if paren == 0 && angle == 0 && bracket == 0 && brace == 0 && !squash && ch == '=' {
            let prev = idx.checked_sub(1).and_then(|i| bytes.get(i)).copied();
            let next = bytes.get(idx + 1).copied();
            if !matches!(prev, Some(b'<' | b'>' | b'!' | b':' | b'='))
                && !matches!(next, Some(b'=' | b'>'))
            {
                return true;
            }
        }
        match ch {
            '∥' => squash = !squash,
            '(' => paren += 1,
            ')' => paren = paren.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            '{' => brace += 1,
            '}' => brace = brace.saturating_sub(1),
            '<' => angle += 1,
            '>' => {
                if idx == 0 || bytes[idx - 1] != b'-' {
                    angle = angle.saturating_sub(1);
                }
            }
            _ => {}
        }
    }
    false
}

fn leading_path(s: &str) -> &str {
    let mut end = 0usize;
    let bytes = s.as_bytes();
    while end < s.len() {
        if bytes[end..].starts_with(b"::") {
            end += 2;
            continue;
        }
        let ch = s[end..].chars().next().unwrap();
        if is_ident_char(ch) {
            end += ch.len_utf8();
        } else {
            break;
        }
    }
    s[..end].trim_end_matches(':')
}

fn trailing_ident(s: &str) -> (usize, &str) {
    let mut start = s.len();
    for (idx, ch) in s.char_indices().rev() {
        if is_ident_char(ch) {
            start = idx;
        } else {
            break;
        }
    }
    let ident = &s[start..];
    if ident.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        return (s.len(), "");
    }
    (start, ident)
}

fn is_ident_char(c: char) -> bool {
    c.is_alphanumeric() || c == '_' || c == '\''
}

/// Lightweight syntactic fallback for half-typed buffers that failed to parse:
/// inspects an open `let x: T = ...` or the enclosing `fn ... -> T {` /
/// `theorem ...: T {` header before `at`.
fn enclosing_expected_type(source: &str, at: usize) -> Option<String> {
    let before = &source[..at];
    // 1. Current incomplete `let name: Type = ...` statement.
    let stmt_start = before
        .rfind([';', '{', '}'])
        .map_or(0, |i| i + 1);
    let stmt = before[stmt_start..].trim_start();
    if let Some(rest) = strip_keyword(stmt, "let").or_else(|| strip_keyword(stmt, "have"))
        && let Some(eq_idx) = rest.find('=')
        && !rest[eq_idx..].starts_with("=>")
        && let Some(colon_idx) = rest[..eq_idx].find(':')
    {
        let ty = rest[colon_idx + 1..eq_idx].trim();
        if !ty.is_empty() {
            return Some(ty.to_string());
        }
    }

    // 2. Walk backward to the enclosing unclosed `{`.
    let open_brace = find_enclosing_open_brace(before)?;
    let header_slice = &before[..open_brace];
    let header_start = header_slice
        .rfind(['}', ';'])
        .map_or(0, |i| i + 1);
    let header = header_slice[header_start..].trim();

    // `fn name(...) -> ReturnType` or `fn name(...) → ReturnType`
    if let Some(after_params) = after_header_params(header) {
        let after_params = after_params.trim();
        if let Some(ret) = after_params
            .strip_prefix("->")
            .or_else(|| after_params.strip_prefix('→'))
            .or_else(|| after_params.strip_prefix(':'))
        {
            let ret = strip_trailing_clauses(ret.trim());
            if !ret.is_empty() {
                return Some(ret.to_string());
            }
        }
    }
    None
}

/// Lightweight syntactic fallback for `var.` on half-typed buffers: looks for
/// `var: Type` in the enclosing declaration's parameters or preceding `let`s.
fn syntactic_local_type(source: &str, at: usize, var_name: &str) -> Option<String> {
    let before = &source[..at];
    let open_brace = find_enclosing_open_brace(before)?;
    // Check `let var_name: Type =` inside the block first (innermost wins).
    let body = &before[open_brace + 1..];
    for line in body.rsplit(';') {
        let stmt = line.trim();
        if let Some(rest) = strip_keyword(stmt, "let").or_else(|| strip_keyword(stmt, "have"))
            && let Some(after_name) = strip_keyword(rest.trim_start(), var_name)
            && let Some(after_colon) = after_name.trim_start().strip_prefix(':')
        {
            let ty = after_colon.split('=').next().unwrap_or(after_colon).trim();
            if !ty.is_empty() {
                return Some(ty.to_string());
            }
        }
    }
    // Check parameter list before `{`: `(..., var_name: Type, ...)`.
    let header_slice = &before[..open_brace];
    let header_start = header_slice.rfind(['}', ';']).map_or(0, |i| i + 1);
    let header = &header_slice[header_start..];
    let open_paren = header.find('(')?;
    let close_paren = header.rfind(')')?;
    if open_paren >= close_paren {
        return None;
    }
    let params = &header[open_paren + 1..close_paren];
    for param in split_top_level_commas(params) {
        let param = param.trim().trim_start_matches('{').trim_end_matches('}').trim();
        let param = strip_keyword(param, "self").unwrap_or(param).trim();
        if let Some(after_name) = strip_keyword(param, var_name)
            && let Some(after_colon) = after_name.trim_start().strip_prefix(':')
        {
            let ty = after_colon.split(":=").next().unwrap_or(after_colon).trim();
            if !ty.is_empty() {
                return Some(ty.to_string());
            }
        }
    }
    None
}

fn find_enclosing_open_brace(before: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, ch) in before.char_indices().rev() {
        match ch {
            '}' => depth += 1,
            '{' => {
                if depth == 0 {
                    return Some(idx);
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    None
}

fn after_header_params(header: &str) -> Option<&str> {
    // Find matching `)` of the header's parameter list.
    let open = header.find('(')?;
    let mut depth = 0usize;
    for (idx, ch) in header[open..].char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(&header[open + idx + 1..]);
                }
            }
            _ => {}
        }
    }
    None
}

fn strip_trailing_clauses(ret: &str) -> &str {
    for kw in ["decreases", "depth", "unfolding", "where"] {
        if let Some(idx) = ret.find(kw)
            && idx > 0
            && ret[..idx].chars().last().is_some_and(char::is_whitespace)
        {
            return ret[..idx].trim();
        }
    }
    ret
}

fn split_top_level_commas(s: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let mut start = 0usize;
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' | '<' | '[' | '{' => depth += 1,
            ')' | '>' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&s[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&s[start..]);
    parts
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_nominal_heads_from_surface_types() {
        assert_eq!(expected_type_head("Option<Nat>").as_deref(), Some("Option"));
        assert_eq!(expected_type_head("option::Option<Nat>").as_deref(), Some("Option"));
        assert_eq!(expected_type_head("Result<Nat, String>").as_deref(), Some("Result"));
        assert_eq!(expected_type_head("(n: Nat) -> Le(n, n)").as_deref(), Some("Le"));
        assert_eq!(expected_type_head("∀ n: Nat, Le(n, n)").as_deref(), Some("Le"));
        assert_eq!(expected_type_head("{A: Type} → List<A> → Option<A>").as_deref(), Some("Option"));
        assert_eq!(expected_type_head("[Nat; 2]").as_deref(), Some("Vec"));
        assert_eq!(expected_type_head("∥n = n∥").as_deref(), Some("Squash"));
        assert_eq!(expected_type_head("Fin(Succ(n))").as_deref(), Some("Fin"));
        assert_eq!(expected_type_head("x = y"), None);
    }

    #[test]
    fn completes_expected_type_and_qualified_and_dot_deterministically() {
        let src = "\
inductive Foo { MkFoo(v: Nat), EmptyFoo }
fn Foo::zero() -> Foo { EmptyFoo }
fn Foo::val(self f: Foo) -> Nat { match f { MkFoo(v) => v, EmptyFoo => 0 } }
record Point { x: Nat, y: Nat }
fn Point::origin() -> Point { Point { x: 0, y: 0 } }
fn Point::sum(p: Point) -> Nat { p.x }
";
        let file = parse_file(src).unwrap();
        let mut catalog = MemberCatalog::with_prelude();
        catalog.index_file("user", src, &file, true, "user");

        // Qualified `Foo::` returns constructors + Foo::* sorted deterministically by name.
        let live_qual = "fn f() -> Foo { Foo:: }";
        let at_qual = live_qual.find("Foo::").unwrap() + "Foo::".len();
        let items = complete(live_qual, None, Some(&catalog), at_qual);
        let labels: Vec<&str> = items.iter().map(|i| i["label"].as_str().unwrap()).collect();
        assert_eq!(labels, vec!["EmptyFoo", "MkFoo", "val", "zero"]);
        assert_eq!(items[0]["kind"], KIND_CONSTRUCTOR);
        assert_eq!(items[2]["kind"], KIND_METHOD);
        assert_eq!(items[3]["kind"], KIND_FUNCTION);

        // Checking position fallback on half-typed body `fn f() -> Foo {  }`.
        let live_check = "fn f() -> Foo {  }";
        let at_check = live_check.find("{ ").unwrap() + 2;
        let items = complete(live_check, None, Some(&catalog), at_check);
        let labels: Vec<&str> = items.iter().map(|i| i["label"].as_str().unwrap()).collect();
        assert_eq!(labels, vec!["EmptyFoo", "MkFoo", "val", "zero"]);
        assert_eq!(items[3]["insertText"], "zero");

        // Dot completion on `p.` suggests record fields and receiver methods only.
        let live_dot = "fn f(p: Point) -> Nat { p. }";
        let at_dot = live_dot.find("p.").unwrap() + 2;
        let items = complete(live_dot, None, Some(&catalog), at_dot);
        let labels: Vec<&str> = items.iter().map(|i| i["label"].as_str().unwrap()).collect();
        assert_eq!(labels, vec!["sum", "x", "y"]);
    }
}
