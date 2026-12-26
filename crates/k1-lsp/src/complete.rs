//! Code completion (`textDocument/completion`):
//! 1. `import <prefix>` — module paths from the project and `lib/`
//! 2. `Type::<prefix>` — constructors, fields, and `Type::member` declarations
//! 3. `expr.<prefix>` — record/class fields and methods of `expr`'s type
//! 4. In-scope names, expected-type constructors/members, and auto-import
//!    completions from unimported project and library modules (with
//!    `additionalTextEdits` inserting `import <module>;`).
//! 5. `\dvd` — a sign by its name (`signs.rs`)
//!
//! Deterministic `BTreeMap` ordering throughout; works even while a buffer has
//! syntax errors by falling back to the last parsed declaration table and
//! syntactic scanning around the cursor.
use crate::nav::{DeclEntry, collect_decls, collect_workspace_files, type_head_name};
use crate::protocol::position;
use heather_elab_v2_arena::{InfoItem, goal_at, type_at};
use heather_k1_modules::editor::EditorSession;
use heather_k1_modules::files;
use heather_syntax_v2::{Item, parse_file};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

// LSP CompletionItemKind constants.
const CK_METHOD: u8 = 2;
const CK_FUNCTION: u8 = 3;
const CK_CONSTRUCTOR: u8 = 4;
const CK_FIELD: u8 = 5;
const CK_VARIABLE: u8 = 6;
const CK_CLASS: u8 = 7;
const CK_INTERFACE: u8 = 8;
const CK_MODULE: u8 = 9;
const CK_ENUM: u8 = 13;
const CK_CONSTANT: u8 = 21;
const CK_STRUCT: u8 = 22;

fn symbol_kind_to_completion_kind(sk: u8) -> u8 {
    match sk {
        2 | 3 => CK_MODULE,
        6 => CK_METHOD,
        8 => CK_FIELD,
        9 => CK_CONSTRUCTOR,
        10 => CK_ENUM,
        11 => CK_INTERFACE,
        12 => CK_FUNCTION,
        14 => CK_CONSTANT,
        23 => CK_STRUCT,
        _ => CK_CLASS,
    }
}

#[derive(Clone, Debug)]
struct Candidate {
    label: String,
    kind: u8,
    detail: String,
    sort_group: u8,
    import_module: Option<String>,
}

/// Live selective-import restrictions parsed from `source`, so completion
/// respects `import M::{a, b};` immediately even before a background check finishes.
/// Maps module path -> `None` (whole-module import) or `Some(selected_names)`.
fn live_import_filters(source: &str) -> BTreeMap<String, Option<BTreeSet<String>>> {
    let ast = parse_file(source);
    let mut filters: BTreeMap<String, Option<BTreeSet<String>>> = BTreeMap::new();
    for &root in &ast.roots {
        let Item::Import(parts) = &ast[root].kind.item else { break };
        let module = parts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
        let sel = ast.selections.iter().find(|(id, _)| *id == root).map(|(_, names)| {
            names.iter().map(|n| ast[n.kind].to_owned()).collect::<BTreeSet<_>>()
        });
        match (filters.get_mut(&module), sel) {
            (Some(existing @ Some(_)), None) => *existing = None,
            (Some(Some(existing)), Some(more)) => existing.extend(more),
            (Some(None), _) => {}
            (None, sel) => {
                filters.insert(module, sel);
            }
        }
    }
    filters
}

fn live_allows_decl(filters: &BTreeMap<String, Option<BTreeSet<String>>>, module: &str, d: &DeclEntry) -> bool {
    let Some(Some(selected)) = filters.get(module) else { return true };
    if selected.contains(&d.qualified) || selected.contains(&d.name) {
        return true;
    }
    if let Some(owner) = &d.owner {
        if selected.contains(owner) {
            return true;
        }
        if let Some((owner_qual, _)) = d.qualified.rsplit_once("::") && selected.contains(owner_qual) {
            return true;
        }
    }
    false
}

/// Compute completion items at UTF-8 byte offset `pos`.
#[allow(clippy::too_many_arguments)]
pub fn complete(
    current_path: &Path,
    source: &str,
    pos: u32,
    items: &[InfoItem],
    last_good_decls: &[DeclEntry],
    session: &EditorSession,
    upstream: &[files::Source],
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    library_dir: Option<&Path>,
) -> Vec<Value> {
    let idx = (pos as usize).min(source.len());
    let before = &source[..idx];

    // 1. `import <prefix>` module path completion.
    if let Some(mod_prefix) = import_line_prefix(before) {
        return complete_import_paths(mod_prefix, current_path, workspace_roots, library_dir);
    }

    if let Some(signs) = crate::signs::complete(source, idx) { return signs }

    let live_filters = live_import_filters(source);
    let upstream_visible = |module: &str, d: &DeclEntry| -> bool {
        !d.private
            && live_allows_decl(&live_filters, module, d)
            && session.is_imported_visible(module, &d.qualified, d.owner.as_deref(), d.kind == 8)
    };
    let upstream_dot_visible = |module: &str, d: &DeclEntry| -> bool {
        !d.private && session.is_imported_public(module, &d.qualified, d.kind == 8)
    };

    // Current-file declarations: prefer live parse, merge `last_good_decls` for half-typed buffers.
    let mut local_decls = collect_decls(source).to_vec();
    if local_decls.is_empty() && !last_good_decls.is_empty() {
        local_decls = last_good_decls.to_vec();
    } else if !last_good_decls.is_empty() {
        let have: BTreeSet<String> = local_decls.iter().map(|d| d.qualified.clone()).collect();
        for d in last_good_decls {
            if !have.contains(&d.qualified) {
                local_decls.push(d.clone());
            }
        }
    }

    let import_insert = import_insert_position(source);
    let imported_modules: BTreeSet<String> = upstream.iter().map(|s| s.name.clone()).collect();

    // 2. Qualified `Type::<prefix>` completion.
    if let Some((owner, prefix)) = qualified_prefix(before) {
        let mut out: BTreeMap<String, Candidate> = BTreeMap::new();
        add_builtin_members(&owner, &prefix, &mut out);
        for d in &local_decls {
            if matches_owner(d, &owner) && starts_with_ci(&d.name, &prefix) {
                insert_candidate(&mut out, Candidate {
                    label: d.name.clone(),
                    kind: symbol_kind_to_completion_kind(d.kind),
                    detail: d.qualified.clone(),
                    sort_group: 0,
                    import_module: None,
                });
            }
        }
        for src in upstream {
            for d in collect_decls(&src.text).iter() {
                if upstream_visible(&src.name, d) && matches_owner(d, &owner) && starts_with_ci(&d.name, &prefix) {
                    insert_candidate(&mut out, Candidate {
                        label: d.name.clone(),
                        kind: symbol_kind_to_completion_kind(d.kind),
                        detail: format!("{} ({})", d.qualified, src.name),
                        sort_group: 1,
                        import_module: None,
                    });
                }
            }
        }
        // Also search unimported project & library modules for `owner::member` with auto-import!
        if out.is_empty() {
            for (mod_name, text) in unimported_modules(current_path, &imported_modules, open_docs, workspace_roots, library_dir) {
                for d in collect_decls(&text).iter() {
                    if !d.private && matches_owner(d, &owner) && starts_with_ci(&d.name, &prefix) {
                        insert_candidate(&mut out, Candidate {
                            label: d.name.clone(),
                            kind: symbol_kind_to_completion_kind(d.kind),
                            detail: format!("{} (import {mod_name};)", d.qualified),
                            sort_group: 2,
                            import_module: Some(mod_name.clone()),
                        });
                    }
                }
            }
        }
        return render_candidates(out, &import_insert);
    }

    // 3. Receiver dot `expr.<prefix>` completion.
    if let Some((dot_pos, receiver_ident, prefix)) = dot_prefix(before) {
        let owner = dot_pos
            .checked_sub(1)
            .and_then(|p| type_at(items, p as u32))
            .and_then(|t| t.inferred.or(t.expected))
            .and_then(type_head_name)
            .or_else(|| syntactic_var_type(before, &receiver_ident));
        let Some(owner) = owner else { return Vec::new() };
        let mut out: BTreeMap<String, Candidate> = BTreeMap::new();
        for d in &local_decls {
            if is_dot_member(d, &owner) && starts_with_ci(&d.name, &prefix) {
                insert_candidate(&mut out, Candidate {
                    label: d.name.clone(),
                    kind: symbol_kind_to_completion_kind(d.kind),
                    detail: d.qualified.clone(),
                    sort_group: if d.kind == 8 { 0 } else { 1 },
                    import_module: None,
                });
            }
        }
        for src in upstream {
            for d in collect_decls(&src.text).iter() {
                if upstream_dot_visible(&src.name, d) && is_dot_member(d, &owner) && starts_with_ci(&d.name, &prefix) {
                    insert_candidate(&mut out, Candidate {
                        label: d.name.clone(),
                        kind: symbol_kind_to_completion_kind(d.kind),
                        detail: format!("{} ({})", d.qualified, src.name),
                        sort_group: if d.kind == 8 { 0 } else { 1 },
                        import_module: None,
                    });
                }
            }
        }
        return render_candidates(out, &import_insert);
    }

    // 4. General expression / identifier completion: expected type, locals, in-scope, and auto-imports.
    let prefix = trailing_ident(before);
    let expected_owner = goal_at(items, pos)
        .map(|g| g.goal)
        .or_else(|| type_at(items, pos).and_then(|t| t.expected))
        .and_then(type_head_name)
        .or_else(|| syntactic_return_type(before));

    let mut out: BTreeMap<String, Candidate> = BTreeMap::new();

    // 4a. Expected-type constructors and members first (group 0).
    if let Some(owner) = &expected_owner {
        add_builtin_members(owner, prefix, &mut out);
        for d in &local_decls {
            if matches_owner(d, owner) && starts_with_ci(&d.name, prefix) {
                insert_candidate(&mut out, Candidate {
                    label: d.name.clone(),
                    kind: symbol_kind_to_completion_kind(d.kind),
                    detail: d.qualified.clone(),
                    sort_group: 0,
                    import_module: None,
                });
            }
        }
        for src in upstream {
            for d in collect_decls(&src.text).iter() {
                if upstream_visible(&src.name, d) && matches_owner(d, owner) && starts_with_ci(&d.name, prefix) {
                    insert_candidate(&mut out, Candidate {
                        label: d.name.clone(),
                        kind: symbol_kind_to_completion_kind(d.kind),
                        detail: format!("{} ({})", d.qualified, src.name),
                        sort_group: 0,
                        import_module: None,
                    });
                }
            }
        }
    }

    // 4b. Local bindings from info-tree context or syntactic scan (group 1).
    if let Some(g) = goal_at(items, pos) {
        for (name, ty) in g.context {
            if starts_with_ci(name, prefix) {
                insert_candidate(&mut out, Candidate {
                    label: name.clone(),
                    kind: CK_VARIABLE,
                    detail: ty.clone(),
                    sort_group: 1,
                    import_module: None,
                });
            }
        }
    } else {
        for (name, ty) in syntactic_locals(before) {
            if starts_with_ci(&name, prefix) {
                insert_candidate(&mut out, Candidate {
                    label: name,
                    kind: CK_VARIABLE,
                    detail: ty,
                    sort_group: 1,
                    import_module: None,
                });
            }
        }
    }

    // 4c. Current file & imported declarations (group 2).
    for d in &local_decls {
        if d.kind != 8 && starts_with_ci(&d.name, prefix) {
            insert_candidate(&mut out, Candidate {
                label: d.name.clone(),
                kind: symbol_kind_to_completion_kind(d.kind),
                detail: d.qualified.clone(),
                sort_group: 2,
                import_module: None,
            });
        }
    }
    for src in upstream {
        for d in collect_decls(&src.text).iter() {
            if d.kind != 8 && upstream_visible(&src.name, d) && starts_with_ci(&d.name, prefix) {
                insert_candidate(&mut out, Candidate {
                    label: d.name.clone(),
                    kind: symbol_kind_to_completion_kind(d.kind),
                    detail: format!("{} ({})", d.qualified, src.name),
                    sort_group: 2,
                    import_module: None,
                });
            }
        }
    }

    // 4d. Auto-import candidates from unimported workspace & library files (group 3),
    // triggered once the user has typed at least 1 character (avoids huge unfiltered lists).
    if !prefix.is_empty() {
        for (mod_name, text) in unimported_modules(current_path, &imported_modules, open_docs, workspace_roots, library_dir) {
            for d in collect_decls(&text).iter() {
                if d.kind == 8 || d.private {
                    continue;
                }
                if starts_with_ci(&d.name, prefix) && !out.contains_key(&d.name) {
                    insert_candidate(&mut out, Candidate {
                        label: d.name.clone(),
                        kind: symbol_kind_to_completion_kind(d.kind),
                        detail: format!("import {mod_name};"),
                        sort_group: 3,
                        import_module: Some(mod_name.clone()),
                    });
                }
            }
        }
    }

    render_candidates(out, &import_insert)
}

fn insert_candidate(out: &mut BTreeMap<String, Candidate>, cand: Candidate) {
    match out.get(&cand.label) {
        Some(existing) if existing.sort_group <= cand.sort_group => {}
        _ => {
            out.insert(cand.label.clone(), cand);
        }
    }
}

fn render_candidates(map: BTreeMap<String, Candidate>, import_insert: &Value) -> Vec<Value> {
    let mut items: Vec<Candidate> = map.into_values().collect();
    items.sort_by(|a, b| (a.sort_group, &a.label).cmp(&(b.sort_group, &b.label)));
    items.truncate(150);
    items
        .into_iter()
        .map(|c| {
            let mut obj = json!({
                "label": c.label,
                "kind": c.kind,
                "detail": c.detail,
                "sortText": format!("{}_{}", c.sort_group, c.label),
            });
            if let Some(module) = c.import_module {
                obj.as_object_mut().unwrap().insert(
                    "additionalTextEdits".into(),
                    json!([{
                        "range": { "start": import_insert, "end": import_insert },
                        "newText": format!("import {module};\n"),
                    }]),
                );
            }
            obj
        })
        .collect()
}

fn add_builtin_members(owner: &str, prefix: &str, out: &mut BTreeMap<String, Candidate>) {
    if owner == "Nat" {
        for (name, detail) in [("Zero", "Zero: Nat"), ("Succ", "Succ(n: Nat): Nat")] {
            if starts_with_ci(name, prefix) {
                insert_candidate(out, Candidate {
                    label: name.into(),
                    kind: CK_CONSTRUCTOR,
                    detail: detail.into(),
                    sort_group: 0,
                    import_module: None,
                });
            }
        }
    }
}

fn matches_owner(d: &DeclEntry, owner: &str) -> bool {
    d.owner.as_deref() == Some(owner)
        || d.qualified.starts_with(&format!("{owner}::"))
        || d.qualified.contains(&format!("::{owner}::"))
}

fn is_dot_member(d: &DeclEntry, owner: &str) -> bool {
    // Fields (kind 8) and methods/functions owned by `owner` (kinds 6 or 12).
    matches!(d.kind, 6 | 8 | 12) && matches_owner(d, owner)
}

fn starts_with_ci(word: &str, prefix: &str) -> bool {
    if prefix.is_empty() {
        return true;
    }
    word.to_ascii_lowercase().starts_with(&prefix.to_ascii_lowercase())
}

pub(crate) use heather_syntax_v2::in_name as is_ident_char;

fn trailing_ident(before: &str) -> &str {
    let start = before
        .char_indices()
        .rev()
        .take_while(|&(_, c)| is_ident_char(c))
        .last()
        .map_or(before.len(), |(i, _)| i);
    &before[start..]
}

fn qualified_prefix(before: &str) -> Option<(String, String)> {
    let prefix = trailing_ident(before);
    let head = &before[..before.len() - prefix.len()];
    let owner_part = head.strip_suffix("::")?;
    let owner = trailing_ident(owner_part);
    if owner.is_empty() {
        return None;
    }
    Some((owner.to_owned(), prefix.to_owned()))
}

fn dot_prefix(before: &str) -> Option<(usize, String, String)> {
    let prefix = trailing_ident(before);
    let head = &before[..before.len() - prefix.len()];
    let recv_part = head.strip_suffix('.')?;
    if recv_part.ends_with('.') {
        return None;
    }
    let dot_pos = recv_part.len();
    let recv_ident = trailing_ident(recv_part.trim_end());
    Some((dot_pos, recv_ident.to_owned(), prefix.to_owned()))
}

fn import_line_prefix(before: &str) -> Option<&str> {
    let line_start = before.rfind('\n').map_or(0, |i| i + 1);
    let line = before[line_start..].trim_start();
    let rest = line.strip_prefix("import ")?;
    if rest.contains(';') || rest.contains('{') {
        return None;
    }
    Some(rest.trim())
}

fn complete_import_paths(
    prefix: &str,
    current_path: &Path,
    workspace_roots: &[PathBuf],
    library_dir: Option<&Path>,
) -> Vec<Value> {
    let mut modules: BTreeSet<String> = BTreeSet::new();
    for (name, _) in discover_candidate_modules(current_path, workspace_roots, library_dir) {
        if starts_with_ci(&name, prefix) {
            modules.insert(name);
        }
    }
    modules
        .into_iter()
        .take(100)
        .map(|m| {
            json!({
                "label": m,
                "kind": CK_MODULE,
                "detail": format!("import {m};"),
            })
        })
        .collect()
}

/// Position right after the last `import ...;` line (or `{ line: 0, character: 0 }`).
pub fn import_insert_position(source: &str) -> Value {
    let ast = parse_file(source);
    let mut last_import_end: Option<usize> = None;
    for &root in &ast.roots {
        if matches!(ast[root].kind.item, Item::Import(_)) {
            let end = ast[root].span.end as usize;
            let after_nl = source[end..].find('\n').map_or(source.len(), |i| end + i + 1);
            last_import_end = Some(after_nl);
        } else {
            break;
        }
    }
    match last_import_end {
        Some(offset) => position(source, offset),
        None => json!({ "line": 0, "character": 0 }),
    }
}

/// Discover `(module_name, path)` pairs across project roots and `lib/` in deterministic order.
fn discover_candidate_modules(
    current_path: &Path,
    workspace_roots: &[PathBuf],
    library_dir: Option<&Path>,
) -> BTreeMap<String, PathBuf> {
    let mut out = BTreeMap::new();
    let current_dir = current_path.parent();

    // Project / sibling files.
    let mut search_roots = workspace_roots.to_vec();
    if let Some(dir) = current_dir && !search_roots.iter().any(|r| current_path.starts_with(r)) {
        search_roots.push(dir.to_path_buf());
    }
    for root in &search_roots {
        let base = if root.join("heather.toml").is_file() && root.join("src").is_dir() {
            root.join("src")
        } else {
            root.clone()
        };
        let files = collect_workspace_files(&BTreeMap::new(), std::slice::from_ref(&base));
        for f in files {
            if f == current_path {
                continue;
            }
            if let Ok(rel) = f.strip_prefix(&base) {
                let name = rel
                    .with_extension("")
                    .to_string_lossy()
                    .replace(std::path::MAIN_SEPARATOR, "::");
                if !name.is_empty() && !name.starts_with("lib::") {
                    out.entry(name).or_insert(f);
                }
            }
        }
    }

    // Standard library (`lib/std/...`).
    if let Some(lib) = library_dir {
        let std_dir = lib.join("std");
        if std_dir.is_dir() {
            let lib_canon = lib.canonicalize().unwrap_or_else(|_| lib.to_path_buf());
            let files = collect_workspace_files(&BTreeMap::new(), &[std_dir]);
            for f in files {
                if f == current_path {
                    continue;
                }
                if let Ok(rel) = f.strip_prefix(&lib_canon) {
                    let name = rel
                        .with_extension("")
                        .to_string_lossy()
                        .replace(std::path::MAIN_SEPARATOR, "::");
                    if !name.is_empty() {
                        out.entry(name).or_insert(f);
                    }
                }
            }
        }
    }
    out
}

fn unimported_modules(
    current_path: &Path,
    imported: &BTreeSet<String>,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    library_dir: Option<&Path>,
) -> Vec<(String, String)> {
    let mut out = Vec::new();
    for (mod_name, path) in discover_candidate_modules(current_path, workspace_roots, library_dir) {
        if imported.contains(&mod_name) {
            continue;
        }
        let text = match open_docs.get(&path) {
            Some(t) => t.clone(),
            None => match fs::read_to_string(&path) {
                Ok(t) => t,
                Err(_) => continue,
            },
        };
        out.push((mod_name, text));
    }
    out
}

/// Syntactic fallback for receiver type in half-typed buffers (`fn f(p: Point) -> Nat { p. }`).
fn syntactic_var_type(before: &str, var: &str) -> Option<String> {
    if var.is_empty() {
        return None;
    }
    for (name, ty) in syntactic_locals(before).into_iter().rev() {
        if name == var {
            return type_head_name(&ty);
        }
    }
    None
}

/// Syntactic fallback for enclosing `fn ... -> ReturnType { ...` in half-typed buffers.
fn syntactic_return_type(before: &str) -> Option<String> {
    let brace = find_enclosing_open_brace(before)?;
    let header = &before[..brace];
    let arrow = header.rfind("->").or_else(|| header.rfind('→'))?;
    let after = if header[arrow..].starts_with("->") {
        &header[arrow + 2..]
    } else {
        &header[arrow + '→'.len_utf8()..]
    };
    type_head_name(after)
}

/// Scan the enclosing declaration header and preceding `let`/`have` lines for `name: Type`.
fn syntactic_locals(before: &str) -> Vec<(String, String)> {
    let mut out = Vec::new();
    let decl_start = before
        .rfind("\nfn ")
        .or_else(|| before.rfind("\ntheorem "))
        .map_or(0, |i| i + 1);
    let slice = &before[decl_start..];
    if let Some(open) = slice.find('(')
        && let Some(close) = matching_paren(&slice[open..])
    {
        let params = &slice[open + 1..open + close];
        for part in params.split(',') {
            if let Some((lhs, rhs)) = part.split_once(':') {
                let ty = rhs.trim();
                for name in lhs.split_whitespace() {
                    if matches!(name, "implicit" | "inst" | "mut" | "self") {
                        continue;
                    }
                    let clean = name.trim_matches(|c: char| !is_ident_char(c));
                    if !clean.is_empty() {
                        out.push((clean.to_owned(), ty.to_owned()));
                    }
                }
            }
        }
    }
    for line in slice.lines() {
        let trimmed = line.trim();
        for kw in ["let ", "have ", "var ", "const "] {
            if let Some(rest) = trimmed.strip_prefix(kw) {
                let name = rest.split(|c: char| !is_ident_char(c)).next().unwrap_or("");
                if !name.is_empty() {
                    let ty = rest
                        .strip_prefix(name)
                        .and_then(|r| r.trim_start().strip_prefix(':'))
                        .and_then(|r| r.split(":=").next())
                        .and_then(|r| r.split('=').next())
                        .map(|s| s.trim().to_owned())
                        .unwrap_or_default();
                    out.push((name.to_owned(), ty));
                }
            }
        }
    }
    out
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

fn matching_paren(s: &str) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, ch) in s.char_indices() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return Some(idx);
                }
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_qualified_and_dot_prefixes() {
        assert_eq!(qualified_prefix("fn f() -> Foo { Foo::m"), Some(("Foo".into(), "m".into())));
        assert_eq!(qualified_prefix("fn f() -> Foo { Foo::"), Some(("Foo".into(), "".into())));
        assert_eq!(dot_prefix("fn f(p: Point) -> Nat { p."), Some((25, "p".into(), "".into())));
        assert_eq!(dot_prefix("fn f(p: Point) -> Nat { p.x"), Some((25, "p".into(), "x".into())));
    }

    #[test]
    fn syntactic_fallback_finds_param_type_for_half_typed_dot() {
        let src = "fn f(p: Point) -> Nat { p.";
        assert_eq!(syntactic_var_type(src, "p").as_deref(), Some("Point"));
        assert_eq!(syntactic_return_type(src).as_deref(), Some("Nat"));
    }

    #[test]
    fn completion_respects_selective_imports_and_priv_visibility() {
        let dir = std::env::temp_dir().join(format!("heather-k1-lsp-complete-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let cache = dir.join("cache");

        let helper_src = "\
fn alpha() -> Nat { 1 }
fn beta() -> Nat { 2 }
priv fn secret() -> Nat { 3 }
inductive Color { Red, Blue }
";
        let other_src = "\
fn unimported_pub() -> Nat { 10 }
priv fn unimported_priv() -> Nat { 20 }
";
        let main_src = "\
import helper::{alpha};
fn use_it() -> Nat { alpha() }
";
        let helper_path = dir.join("helper.hthr");
        let other_path = dir.join("other.hthr");
        let main_path = dir.join("main.hthr");
        fs::write(&helper_path, helper_src).unwrap();
        fs::write(&other_path, other_src).unwrap();
        fs::write(&main_path, main_src).unwrap();

        let roots = files::Roots::from(&dir);
        let mut session = EditorSession::default();
        let res = session.check(
            &cache,
            &main_path,
            main_src,
            &roots,
            &BTreeMap::new(),
            &BTreeSet::new(),
            &heather_k1_modules::editor::CheckControl::default(),
            &mut |_| {},
        );
        assert!(res.diagnostics.is_empty(), "diagnostics: {:?}", res.diagnostics);

        let open = BTreeMap::from([(main_path.clone(), main_src.to_owned())]);
        let pos = main_src.find("alpha()").unwrap() as u32;
        let stop = heather_k1_modules::editor::Stop::default();
        let items = session.info_at(main_src, pos, &stop);
        let cands = complete(
            &main_path,
            main_src,
            pos,
            &items,
            &[],
            &session,
            session.upstream_sources(),
            &open,
            std::slice::from_ref(&dir),
            None,
        );
        let names: Vec<&str> = cands.iter().filter_map(|v| v["label"].as_str()).collect();
        assert!(names.contains(&"alpha"), "selected `alpha` should be offered: {names:?}");
        assert!(!names.contains(&"beta"), "unselected `beta` must not be offered: {names:?}");
        assert!(!names.contains(&"secret"), "`priv fn secret` must not be offered: {names:?}");
        assert!(!names.contains(&"Red"), "unselected `Red` must not be offered: {names:?}");

        // Typing prefix `unimported_` offers `unimported_pub` (auto-import) but NEVER `unimported_priv`!
        let edited = "import helper::{alpha};\nfn use_it() -> Nat { unimported_ }";
        let edit_pos = (edited.find("unimported_").unwrap() + "unimported_".len()) as u32;
        let auto_cands = complete(
            &main_path,
            edited,
            edit_pos,
            &[],
            &[],
            &session,
            session.upstream_sources(),
            &open,
            std::slice::from_ref(&dir),
            None,
        );
        let auto_names: Vec<&str> = auto_cands.iter().filter_map(|v| v["label"].as_str()).collect();
        assert!(auto_names.contains(&"unimported_pub"), "auto-import should offer public decl: {auto_names:?}");
        assert!(!auto_names.contains(&"unimported_priv"), "auto-import must not offer priv decl: {auto_names:?}");

        // Selecting a type (`import helper::{Color};`) includes its constructors (`Red`, `Blue`)
        // and still excludes `alpha`, `beta`, `secret`.
        let sel_ty_src = "import helper::{Color};\nfn use_c() -> Color { Red }\n";
        fs::write(&main_path, sel_ty_src).unwrap();
        let res = session.check(
            &cache,
            &main_path,
            sel_ty_src,
            &roots,
            &BTreeMap::new(),
            &BTreeSet::new(),
            &heather_k1_modules::editor::CheckControl::default(),
            &mut |_| {},
        );
        assert!(res.diagnostics.is_empty(), "diagnostics: {:?}", res.diagnostics);
        let pos_c = sel_ty_src.find("Red").unwrap() as u32;
        let items_c = session.info_at(sel_ty_src, pos_c, &stop);
        let cands_c = complete(
            &main_path,
            sel_ty_src,
            pos_c,
            &items_c,
            &[],
            &session,
            session.upstream_sources(),
            &open,
            std::slice::from_ref(&dir),
            None,
        );
        let names_c: Vec<&str> = cands_c.iter().filter_map(|v| v["label"].as_str()).collect();
        assert!(names_c.contains(&"Color"), "selected `Color` should be offered: {names_c:?}");
        assert!(names_c.contains(&"Red"), "constructor `Red` of selected `Color` should be offered: {names_c:?}");
        assert!(names_c.contains(&"Blue"), "constructor `Blue` of selected `Color` should be offered: {names_c:?}");
        assert!(!names_c.contains(&"alpha"), "unselected `alpha` must not be offered: {names_c:?}");
        assert!(!names_c.contains(&"secret"), "`priv fn secret` must not be offered: {names_c:?}");

        let _ = fs::remove_dir_all(&dir);
    }
}
