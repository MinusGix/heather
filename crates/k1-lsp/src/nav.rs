//! Navigation and search: document outline (`textDocument/documentSymbol`),
//! workspace symbol search (`workspace/symbol`), go to definition
//! (`textDocument/definition`), and find references (`textDocument/references`).
use crate::hover::path_at;
use crate::protocol::{path_from_uri, range, uri_from_path};
use heather_elab_v2_arena::{InfoItem, type_at};
use heather_k1_modules::files;
use heather_syntax_v2::{Ast, DeclId, Expr, ExprId, Header, Item, Kind, PatId, Pattern, Span, Stmt, Surface, parse_file};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

// LSP SymbolKind constants.
const SK_MODULE: u8 = 2;
const SK_NAMESPACE: u8 = 3;
const SK_METHOD: u8 = 6;
const SK_FIELD: u8 = 8;
const SK_CONSTRUCTOR: u8 = 9;
const SK_ENUM: u8 = 10;
const SK_INTERFACE: u8 = 11;
const SK_FUNCTION: u8 = 12;
const SK_CONSTANT: u8 = 14;
const SK_STRUCT: u8 = 23;

/// One indexed symbol declared in a file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclEntry {
    pub name: String,
    pub qualified: String,
    pub owner: Option<String>,
    pub kind: u8,
    pub full_span: Span,
    pub name_span: Span,
}

/// Extract all declarations, constructors, and fields from `source` in source order.
pub fn collect_decls(source: &str) -> Vec<DeclEntry> {
    let ast = parse_file(source);
    let mut out = Vec::new();
    collect_decls_in(&ast, &ast.roots, "", &mut out);
    out
}

fn header_qualifier(ast: &Ast<'_>, h: &Header) -> String {
    let mut prefix = String::new();
    for s in &ast.syntax {
        if let Surface::Qualifier(name, parts) = s && *name == h.name {
            for p in parts {
                prefix.push_str(ast[p.kind]);
                prefix.push_str("::");
            }
            break;
        }
    }
    prefix
}

fn is_class_decl(ast: &Ast<'_>, id: DeclId) -> bool {
    ast.syntax.iter().any(|s| matches!(s, Surface::Class(d, _) if *d == id))
}

fn is_receiver_fn(ast: &Ast<'_>, h: &Header) -> bool {
    h.params.iter().any(|p| {
        ast.syntax.iter().any(|s| matches!(s, Surface::Receiver(n) if *n == p.kind.name))
    })
}

fn collect_decls_in(ast: &Ast<'_>, roots: &[DeclId], scope: &str, out: &mut Vec<DeclEntry>) {
    for &id in roots {
        let decl = &ast[id];
        match &decl.kind.item {
            Item::Namespace(ns, children) => {
                let ns_name = ast[ns.kind];
                let next_scope = if ns_name == "section" {
                    scope.to_owned()
                } else {
                    format!("{scope}{ns_name}::")
                };
                collect_decls_in(ast, children, &next_scope, out);
            }
            Item::Mutual(ids) => collect_decls_in(ast, ids, scope, out),
            Item::Fn(h, _, _) => {
                let qual = header_qualifier(ast, h);
                let name = ast[h.name.kind];
                if decl.kind.instance && name == "instance" {
                    continue;
                }
                let qualified = format!("{scope}{qual}{name}");
                let owner = qual.strip_suffix("::").map(str::to_owned);
                let kind = if is_receiver_fn(ast, h) || owner.is_some() {
                    SK_METHOD
                } else if h.params.is_empty() && ast.syntax.iter().any(|s| matches!(s, Surface::Definition(d) if *d == id)) {
                    SK_CONSTANT
                } else {
                    SK_FUNCTION
                };
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner,
                    kind,
                    full_span: decl.span,
                    name_span: h.name.span,
                });
            }
            Item::Theorem(h, _, _) => {
                let qual = header_qualifier(ast, h);
                let name = ast[h.name.kind];
                let qualified = format!("{scope}{qual}{name}");
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_FUNCTION,
                    full_span: decl.span,
                    name_span: h.name.span,
                });
            }
            Item::Axiom(h, _) => {
                let qual = header_qualifier(ast, h);
                let name = ast[h.name.kind];
                let qualified = format!("{scope}{qual}{name}");
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_CONSTANT,
                    full_span: decl.span,
                    name_span: h.name.span,
                });
            }
            Item::Inductive(h, _, ctors) => {
                let qual = header_qualifier(ast, h);
                let ty_name = ast[h.name.kind];
                let ty_qual = format!("{scope}{qual}{ty_name}");
                out.push(DeclEntry {
                    name: ty_name.to_owned(),
                    qualified: ty_qual.clone(),
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_ENUM,
                    full_span: decl.span,
                    name_span: h.name.span,
                });
                for c in ctors {
                    let cname = ast[c.kind.name.kind];
                    out.push(DeclEntry {
                        name: cname.to_owned(),
                        qualified: format!("{ty_qual}::{cname}"),
                        owner: Some(ty_name.to_owned()),
                        kind: SK_CONSTRUCTOR,
                        full_span: c.span,
                        name_span: c.kind.name.span,
                    });
                }
            }
            Item::Struct(h, _, fields) | Item::Coinductive(h, _, fields) => {
                let qual = header_qualifier(ast, h);
                let ty_name = ast[h.name.kind];
                let ty_qual = format!("{scope}{qual}{ty_name}");
                let kind = if matches!(decl.kind.item, Item::Coinductive(..)) || is_class_decl(ast, id) {
                    SK_INTERFACE
                } else {
                    SK_STRUCT
                };
                out.push(DeclEntry {
                    name: ty_name.to_owned(),
                    qualified: ty_qual.clone(),
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind,
                    full_span: decl.span,
                    name_span: h.name.span,
                });
                for f in fields {
                    let fname = ast[f.kind.name.kind];
                    out.push(DeclEntry {
                        name: fname.to_owned(),
                        qualified: format!("{ty_qual}::{fname}"),
                        owner: Some(ty_name.to_owned()),
                        kind: SK_FIELD,
                        full_span: f.span,
                        name_span: f.kind.name.span,
                    });
                }
            }
            Item::Import(_) | Item::Register(_, _) | Item::LinkedDesignation(_, _) => {}
        }
    }
}

/// Hierarchical document outline (`textDocument/documentSymbol`).
pub fn document_symbols(source: &str) -> Vec<Value> {
    let ast = parse_file(source);
    outline_items(source, &ast, &ast.roots)
}

fn outline_items(source: &str, ast: &Ast<'_>, roots: &[DeclId]) -> Vec<Value> {
    let mut out = Vec::new();
    for &id in roots {
        let decl = &ast[id];
        match &decl.kind.item {
            Item::Import(parts) => {
                let path = parts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
                out.push(make_doc_symbol(source, &format!("import {path}"), SK_MODULE, decl.span, decl.span, Vec::new()));
            }
            Item::Namespace(ns, children) => {
                let name = ast[ns.kind];
                let kids = outline_items(source, ast, children);
                out.push(make_doc_symbol(source, name, SK_NAMESPACE, decl.span, ns.span, kids));
            }
            Item::Mutual(ids) => {
                out.extend(outline_items(source, ast, ids));
            }
            Item::Fn(h, _, _) => {
                let qual = header_qualifier(ast, h);
                let label = format!("{qual}{}", ast[h.name.kind]);
                let kind = if is_receiver_fn(ast, h) || !qual.is_empty() {
                    SK_METHOD
                } else {
                    SK_FUNCTION
                };
                out.push(make_doc_symbol(source, &label, kind, decl.span, h.name.span, Vec::new()));
            }
            Item::Theorem(h, _, _) => {
                let qual = header_qualifier(ast, h);
                let label = format!("{qual}{}", ast[h.name.kind]);
                out.push(make_doc_symbol(source, &label, SK_FUNCTION, decl.span, h.name.span, Vec::new()));
            }
            Item::Axiom(h, _) => {
                let qual = header_qualifier(ast, h);
                let label = format!("{qual}{}", ast[h.name.kind]);
                out.push(make_doc_symbol(source, &label, SK_CONSTANT, decl.span, h.name.span, Vec::new()));
            }
            Item::Inductive(h, _, ctors) => {
                let qual = header_qualifier(ast, h);
                let label = format!("{qual}{}", ast[h.name.kind]);
                let kids: Vec<Value> = ctors
                    .iter()
                    .map(|c| {
                        make_doc_symbol(
                            source,
                            ast[c.kind.name.kind],
                            SK_CONSTRUCTOR,
                            c.span,
                            c.kind.name.span,
                            Vec::new(),
                        )
                    })
                    .collect();
                out.push(make_doc_symbol(source, &label, SK_ENUM, decl.span, h.name.span, kids));
            }
            Item::Struct(h, _, fields) | Item::Coinductive(h, _, fields) => {
                let qual = header_qualifier(ast, h);
                let label = format!("{qual}{}", ast[h.name.kind]);
                let kind = if matches!(decl.kind.item, Item::Coinductive(..)) || is_class_decl(ast, id) {
                    SK_INTERFACE
                } else {
                    SK_STRUCT
                };
                let kids: Vec<Value> = fields
                    .iter()
                    .map(|f| {
                        make_doc_symbol(
                            source,
                            ast[f.kind.name.kind],
                            SK_FIELD,
                            f.span,
                            f.kind.name.span,
                            Vec::new(),
                        )
                    })
                    .collect();
                out.push(make_doc_symbol(source, &label, kind, decl.span, h.name.span, kids));
            }
            Item::Register(table, target) => {
                let t = target.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
                out.push(make_doc_symbol(
                    source,
                    &format!("register {} {t}", ast[table.kind]),
                    SK_CONSTANT,
                    decl.span,
                    table.span,
                    Vec::new(),
                ));
            }
            Item::LinkedDesignation(op, target) => {
                let t = target.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::");
                out.push(make_doc_symbol(
                    source,
                    &format!("designation {} := {t}", ast[op.kind]),
                    SK_CONSTANT,
                    decl.span,
                    op.span,
                    Vec::new(),
                ));
            }
        }
    }
    out
}

fn make_doc_symbol(
    source: &str,
    name: &str,
    kind: u8,
    full: Span,
    selection: Span,
    children: Vec<Value>,
) -> Value {
    let sel = if selection.start >= full.start && selection.end <= full.end {
        selection
    } else {
        full
    };
    let mut obj = json!({
        "name": name,
        "kind": kind,
        "range": range(source, full),
        "selectionRange": range(source, sel),
    });
    if !children.is_empty() {
        obj.as_object_mut()
            .unwrap()
            .insert("children".into(), Value::Array(children));
    }
    obj
}

/// Collect all `.hthr` files under `roots` + `open_docs` in deterministic sorted order.
pub fn collect_workspace_files(
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
) -> BTreeSet<PathBuf> {
    let mut files = BTreeSet::new();
    for path in open_docs.keys() {
        files.insert(path.clone());
    }
    for root in workspace_roots {
        walk_hthr(root, &mut files);
    }
    files
}

fn walk_hthr(dir: &Path, out: &mut BTreeSet<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
    paths.sort();
    for path in paths {
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else { continue };
        if matches!(name, ".git" | "target" | "node_modules" | ".dev" | ".claude" | "vendor") {
            continue;
        }
        let Ok(meta) = fs::symlink_metadata(&path) else { continue };
        if meta.file_type().is_symlink() {
            continue;
        }
        if meta.is_dir() {
            walk_hthr(&path, out);
        } else if path.extension().is_some_and(|e| e == "hthr") {
            let canon = path.canonicalize().unwrap_or(path);
            out.insert(canon);
        }
    }
}

/// Project-wide symbol search (`workspace/symbol`), deterministic ordering.
pub fn workspace_symbols(
    query: &str,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
) -> Vec<Value> {
    let needle = query.to_ascii_lowercase();
    let files = collect_workspace_files(open_docs, workspace_roots);
    let mut matches: Vec<(u8, String, String, PathBuf, u32, Value)> = Vec::new();

    for path in files {
        let text = match open_docs.get(&path) {
            Some(t) => t.clone(),
            None => match fs::read_to_string(&path) {
                Ok(t) => t,
                Err(_) => continue,
            },
        };
        let uri = uri_from_path(&path);
        let container = path
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_owned();
        for decl in collect_decls(&text) {
            let lower_name = decl.name.to_ascii_lowercase();
            let lower_qual = decl.qualified.to_ascii_lowercase();
            let rank = if needle.is_empty() {
                2
            } else if lower_name == needle || lower_qual == needle {
                0
            } else if lower_name.starts_with(&needle) || lower_qual.starts_with(&needle) {
                1
            } else if lower_name.contains(&needle) || lower_qual.contains(&needle) {
                2
            } else {
                continue;
            };
            let item = json!({
                "name": decl.qualified,
                "kind": decl.kind,
                "containerName": decl.owner.unwrap_or_else(|| container.clone()),
                "location": {
                    "uri": uri,
                    "range": range(&text, decl.name_span),
                }
            });
            matches.push((rank, lower_name, decl.qualified, path.clone(), decl.name_span.start, item));
        }
    }

    matches.sort_by(|a, b| (a.0, &a.1, &a.2, &a.3, a.4).cmp(&(b.0, &b.1, &b.2, &b.3, b.4)));
    matches.truncate(200);
    matches.into_iter().map(|(_, _, _, _, _, v)| v).collect()
}

/// Resolved target of an identifier at a cursor, used by both `definition` and `references`.
#[derive(Clone, Debug)]
enum Target {
    File(PathBuf),
    Local {
        decl_span: Span,
        def_span: Span,
        name: String,
    },
    Global {
        path: PathBuf,
        source: String,
        def_span: Span,
        qualified: String,
        short: String,
    },
}

/// Go to definition (`textDocument/definition`).
pub fn definition(
    current_path: &Path,
    source: &str,
    pos: u32,
    items: &[InfoItem],
    upstream: &[files::Source],
    imports: &[(String, Span, PathBuf)],
) -> Value {
    let Some(target) = resolve_target(current_path, source, pos, items, upstream, imports) else {
        return Value::Null;
    };
    match target {
        Target::File(path) => json!({
            "uri": uri_from_path(&path),
            "range": { "start": { "line": 0, "character": 0 }, "end": { "line": 0, "character": 0 } }
        }),
        Target::Local { def_span, .. } => json!({
            "uri": uri_from_path(current_path),
            "range": range(source, def_span),
        }),
        Target::Global { path, source: target_src, def_span, .. } => json!({
            "uri": uri_from_path(&path),
            "range": range(&target_src, def_span),
        }),
    }
}

/// Find references (`textDocument/references`), deterministic sorted locations.
#[allow(clippy::too_many_arguments)]
pub fn references(
    current_path: &Path,
    source: &str,
    pos: u32,
    include_declaration: bool,
    items: &[InfoItem],
    upstream: &[files::Source],
    imports: &[(String, Span, PathBuf)],
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
) -> Vec<Value> {
    let Some(target) = resolve_target(current_path, source, pos, items, upstream, imports) else {
        return Vec::new();
    };

    match target {
        Target::File(_) => Vec::new(),
        Target::Local { decl_span, def_span, name } => {
            let ast = parse_file(source);
            let uri = uri_from_path(current_path);
            let mut out = Vec::new();
            for tok in &ast.tokens {
                if tok.span.start < decl_span.start || tok.span.end > decl_span.end {
                    continue;
                }
                if tok.kind != Kind::Ident {
                    continue;
                }
                if &source[tok.span] != name {
                    continue;
                }
                if !include_declaration && tok.span == def_span {
                    continue;
                }
                out.push(json!({ "uri": uri, "range": range(source, tok.span) }));
            }
            out
        }
        Target::Global { path: def_path, def_span, qualified, short, .. } => {
            let mut files = collect_workspace_files(open_docs, workspace_roots);
            files.insert(current_path.to_path_buf());
            files.insert(def_path.clone());

            let def_stem = def_path
                .file_stem()
                .and_then(|s| s.to_str())
                .unwrap_or("")
                .to_owned();

            let mut results: Vec<(String, u32, u32, Value)> = Vec::new();
            for file_path in files {
                let text = if file_path == current_path {
                    source.to_owned()
                } else if let Some(open) = open_docs.get(&file_path) {
                    open.clone()
                } else if let Ok(t) = fs::read_to_string(&file_path) {
                    t
                } else {
                    continue;
                };
                let is_def_file = file_path == def_path;
                let ast = parse_file(&text);
                // Filter unrelated files: check only the defining file or files
                // that import a module ending with the defining file's stem.
                if !is_def_file && !file_mentions_import(&ast, &def_stem) {
                    continue;
                }
                // Check if another file shadows `short` with its own top-level decl.
                let other_decl_spans: BTreeSet<(u32, u32)> = if !is_def_file {
                    collect_decls(&text)
                        .into_iter()
                        .filter(|d| d.name == short)
                        .map(|d| (d.name_span.start, d.name_span.end))
                        .collect()
                } else {
                    BTreeSet::new()
                };
                let uri = uri_from_path(&file_path);
                let mut i = 0usize;
                while i < ast.tokens.len() {
                    let tok = ast.tokens[i];
                    if tok.kind == Kind::Ident && &text.as_str()[tok.span] == short {
                        if is_def_file && !include_declaration && tok.span == def_span {
                            i += 1;
                            continue;
                        }
                        if other_decl_spans.contains(&(tok.span.start, tok.span.end)) {
                            i += 1;
                            continue;
                        }
                        // If qualified as `A::B::short`, check suffix compatibility.
                        let full_here = path_at(&text, tok.span.start).unwrap_or_default();
                        let ok = full_here == short
                            || full_here == qualified
                            || full_here.ends_with(&format!("::{qualified}"))
                            || full_here.ends_with(&format!("::{short}"));
                        if ok {
                            results.push((
                                uri.clone(),
                                tok.span.start,
                                tok.span.end,
                                json!({ "uri": uri, "range": range(&text, tok.span) }),
                            ));
                        }
                    }
                    i += 1;
                }
            }
            results.sort_by(|a, b| (&a.0, a.1, a.2).cmp(&(&b.0, b.1, b.2)));
            results.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1 && a.2 == b.2);
            results.into_iter().map(|(_, _, _, v)| v).collect()
        }
    }
}

fn file_mentions_import(ast: &Ast<'_>, stem: &str) -> bool {
    for &root in &ast.roots {
        if let Item::Import(parts) = &ast[root].kind.item
            && parts.last().is_some_and(|n| ast[n.kind] == stem)
        {
            return true;
        }
    }
    false
}

fn resolve_target(
    current_path: &Path,
    source: &str,
    pos: u32,
    items: &[InfoItem],
    upstream: &[files::Source],
    imports: &[(String, Span, PathBuf)],
) -> Option<Target> {
    let ast = parse_file(source);

    // 1. Cursor on an `import` line (either module path -> file, or selective name -> decl).
    for (mod_name, imp_span, imp_path) in imports {
        if imp_span.start <= pos && pos <= imp_span.end {
            // Check selective import names `import m::{foo, bar};`.
            for (decl_id, names) in &ast.selections {
                if ast[*decl_id].span == *imp_span {
                    for name in names {
                        if name.span.start <= pos && pos <= name.span.end {
                            let wanted = ast[name.kind];
                            if let Some(src) = upstream.iter().find(|s| s.name == *mod_name)
                                && let Some(decl) = find_decl_in_source(&src.text, wanted, None)
                            {
                                return Some(Target::Global {
                                    path: src.path.clone(),
                                    source: src.text.clone(),
                                    def_span: decl.name_span,
                                    qualified: decl.qualified,
                                    short: decl.name,
                                });
                            }
                        }
                    }
                }
            }
            return Some(Target::File(imp_path.clone()));
        }
    }

    // 2. Field/method access after a dot (`receiver.member`).
    if let Some((dot_pos, member)) = dot_member_at(source, pos) {
        let receiver_type = dot_pos
            .checked_sub(1)
            .and_then(|before| type_at(items, before))
            .and_then(|t| t.inferred.or(t.expected))
            .and_then(type_head_name);
        if let Some(owner) = receiver_type.as_deref() {
            if let Some(decl) = find_member_in_source(source, owner, &member) {
                return Some(Target::Global {
                    path: current_path.to_path_buf(),
                    source: source.to_owned(),
                    def_span: decl.name_span,
                    qualified: decl.qualified,
                    short: decl.name,
                });
            }
            for src in upstream {
                if let Some(decl) = find_member_in_source(&src.text, owner, &member) {
                    return Some(Target::Global {
                        path: src.path.clone(),
                        source: src.text.clone(),
                        def_span: decl.name_span,
                        qualified: decl.qualified,
                        short: decl.name,
                    });
                }
            }
        }
    }

    let full = path_at(source, pos)?;
    let short = full.rsplit("::").next().unwrap_or(&full);

    // 3. Bare name -> check local binders in the enclosing declaration first.
    if !full.contains("::")
        && let Some((decl_span, def_span)) = find_local_binder(&ast, pos, short)
    {
        return Some(Target::Local {
            decl_span,
            def_span,
            name: short.to_owned(),
        });
    }

    // 4. Module-qualified path (e.g. `std::core::bool::not` or `helper::magic`).
    if full.contains("::") {
        for src in upstream {
            let prefix = format!("{}::", src.name);
            if let Some(rest) = full.strip_prefix(&prefix)
                && let Some(decl) = find_decl_in_source(&src.text, rest, None)
            {
                return Some(Target::Global {
                    path: src.path.clone(),
                    source: src.text.clone(),
                    def_span: decl.name_span,
                    qualified: decl.qualified,
                    short: decl.name,
                });
            }
        }
    }

    // 5. Current file declarations (exact qualified match or bare name match).
    let enclosing_ns = enclosing_namespace(&ast, pos);
    if let Some(decl) = find_decl_in_source(source, &full, enclosing_ns.as_deref()) {
        return Some(Target::Global {
            path: current_path.to_path_buf(),
            source: source.to_owned(),
            def_span: decl.name_span,
            qualified: decl.qualified,
            short: decl.name,
        });
    }

    // 6. Imported upstream files (including `lib/`).
    for src in upstream {
        if let Some(decl) = find_decl_in_source(&src.text, &full, None) {
            return Some(Target::Global {
                path: src.path.clone(),
                source: src.text.clone(),
                def_span: decl.name_span,
                qualified: decl.qualified,
                short: decl.name,
            });
        }
    }

    None
}

fn dot_member_at(source: &str, pos: u32) -> Option<(u32, String)> {
    let idx = (pos as usize).min(source.len());
    let is_ident = |c: char| c.is_alphanumeric() || c == '_' || c == '\'';
    let mut start = idx;
    while start > 0 {
        let prev = source[..start].chars().next_back()?;
        if is_ident(prev) {
            start -= prev.len_utf8();
        } else {
            break;
        }
    }
    let mut end = idx;
    while end < source.len() {
        let next = source[end..].chars().next()?;
        if is_ident(next) {
            end += next.len_utf8();
        } else {
            break;
        }
    }
    let member = &source[start..end];
    if member.is_empty() {
        return None;
    }
    let before = source[..start].trim_end();
    if before.ends_with('.') && !before.ends_with("..") {
        let dot_pos = (before.len() - 1) as u32;
        Some((dot_pos, member.to_owned()))
    } else {
        None
    }
}

/// Extract the leading nominal type name from a printed type such as
/// `Option<Nat>`, `std::core::option::Option<A>`, or `Point`.
pub fn type_head_name(ty: &str) -> Option<String> {
    let s = ty.trim();
    let end = s
        .find(|c: char| !c.is_alphanumeric() && c != '_' && c != ':')
        .unwrap_or(s.len());
    let head = s[..end].trim_matches(':');
    let short = head.rsplit("::").next()?;
    (!short.is_empty()).then(|| short.to_owned())
}

fn find_member_in_source(source: &str, owner: &str, member: &str) -> Option<DeclEntry> {
    let decls = collect_decls(source);
    let wanted_qual = format!("{owner}::{member}");
    decls
        .into_iter()
        .find(|d| {
            d.name == member
                && (d.owner.as_deref() == Some(owner)
                    || d.qualified == wanted_qual
                    || d.qualified.ends_with(&format!("::{wanted_qual}")))
        })
}

fn find_decl_in_source(source: &str, target: &str, enclosing_ns: Option<&str>) -> Option<DeclEntry> {
    let decls = collect_decls(source);
    // 1. Exact qualified match inside the enclosing namespace first.
    if let Some(ns) = enclosing_ns {
        let in_ns = format!("{ns}{target}");
        if let Some(d) = decls.iter().find(|d| d.qualified == in_ns) {
            return Some(d.clone());
        }
    }
    // 2. Exact qualified match at top level.
    if let Some(d) = decls.iter().find(|d| d.qualified == target) {
        return Some(d.clone());
    }
    // 3. Suffix match for `NS::name` or bare name match.
    let short = target.rsplit("::").next().unwrap_or(target);
    if target.contains("::") {
        if let Some(d) = decls.iter().find(|d| d.qualified.ends_with(&format!("::{target}"))) {
            return Some(d.clone());
        }
    } else if let Some(d) = decls.iter().find(|d| d.name == short) {
        return Some(d.clone());
    }
    None
}

fn enclosing_namespace(ast: &Ast<'_>, pos: u32) -> Option<String> {
    fn walk(ast: &Ast<'_>, roots: &[DeclId], pos: u32, prefix: &str) -> Option<String> {
        for &id in roots {
            let sp = ast[id].span;
            if sp.start <= pos && pos <= sp.end {
                if let Item::Namespace(ns, children) = &ast[id].kind.item {
                    let ns_name = ast[ns.kind];
                    let next = if ns_name == "section" {
                        prefix.to_owned()
                    } else {
                        format!("{prefix}{ns_name}::")
                    };
                    return walk(ast, children, pos, &next).or(Some(next));
                }
            }
        }
        None
    }
    walk(ast, &ast.roots, pos, "")
}

/// Find the innermost local binder named `target` in scope at `pos`.
fn find_local_binder(ast: &Ast<'_>, pos: u32, target: &str) -> Option<(Span, Span)> {
    fn visit_decls(ast: &Ast<'_>, roots: &[DeclId], pos: u32, target: &str) -> Option<(Span, Span)> {
        for &id in roots {
            let decl = &ast[id];
            if pos < decl.span.start || pos > decl.span.end {
                continue;
            }
            match &decl.kind.item {
                Item::Namespace(_, children) | Item::Mutual(children) => {
                    if let Some(found) = visit_decls(ast, children, pos, target) {
                        return Some(found);
                    }
                }
                Item::Fn(h, ty, body) | Item::Theorem(h, ty, body) => {
                    let mut best: Option<Span> = None;
                    for p in &h.params {
                        if ast[p.kind.name.kind] == target && p.kind.name.span.start <= pos {
                            best = Some(p.kind.name.span);
                        }
                    }
                    if ast[*ty].span.start <= pos && pos <= ast[*ty].span.end {
                        find_in_expr(ast, *ty, pos, target, &mut best);
                    }
                    if ast[*body].span.start <= pos && pos <= ast[*body].span.end {
                        find_in_expr(ast, *body, pos, target, &mut best);
                    }
                    return best.map(|def_span| (decl.span, def_span));
                }
                Item::Axiom(h, ty) => {
                    let mut best: Option<Span> = None;
                    for p in &h.params {
                        if ast[p.kind.name.kind] == target && p.kind.name.span.start <= pos {
                            best = Some(p.kind.name.span);
                        }
                    }
                    if ast[*ty].span.start <= pos && pos <= ast[*ty].span.end {
                        find_in_expr(ast, *ty, pos, target, &mut best);
                    }
                    return best.map(|def_span| (decl.span, def_span));
                }
                _ => {}
            }
        }
        None
    }

    fn find_in_pat(ast: &Ast<'_>, pat: PatId, target: &str, best: &mut Option<Span>) {
        match &ast[pat].kind {
            Pattern::Wild | Pattern::Nat(_) => {}
            Pattern::Path(parts, args) => {
                if args.is_none() && parts.len() == 1 && ast[parts[0].kind] == target {
                    *best = Some(parts[0].span);
                }
                if let Some(args) = args {
                    for &a in args {
                        find_in_pat(ast, a, target, best);
                    }
                }
            }
            Pattern::Tuple(ps) => {
                for &p in ps {
                    find_in_pat(ast, p, target, best);
                }
            }
        }
    }

    fn find_in_expr(ast: &Ast<'_>, id: ExprId, pos: u32, target: &str, best: &mut Option<Span>) {
        let node = &ast[id];
        if pos < node.span.start || pos > node.span.end {
            return;
        }
        match &node.kind {
            Expr::Group(e) | Expr::Unary(_, e) | Expr::Project(e, _) | Expr::Try(e) | Expr::By(e) => {
                find_in_expr(ast, *e, pos, target, best);
            }
            Expr::Sort(Some(e)) => find_in_expr(ast, *e, pos, target, best),
            Expr::Tuple(xs) => {
                for &x in xs {
                    find_in_expr(ast, x, pos, target, best);
                }
            }
            Expr::Binary(_, a, b) => {
                find_in_expr(ast, *a, pos, target, best);
                find_in_expr(ast, *b, pos, target, best);
            }
            Expr::Lambda(params, body) => {
                for p in params {
                    if ast[p.kind.name.kind] == target && p.kind.name.span.start <= pos {
                        *best = Some(p.kind.name.span);
                    }
                    find_in_expr(ast, p.kind.ty, pos, target, best);
                }
                find_in_expr(ast, *body, pos, target, best);
            }
            Expr::Call(f, args) | Expr::Generic(f, args, _) => {
                find_in_expr(ast, *f, pos, target, best);
                for a in args {
                    find_in_expr(ast, a.kind.value, pos, target, best);
                }
            }
            Expr::Universes(f, us) => {
                find_in_expr(ast, *f, pos, target, best);
                for &u in us {
                    find_in_expr(ast, u, pos, target, best);
                }
            }
            Expr::If { cond, capture, yes, no } => {
                find_in_expr(ast, *cond, pos, target, best);
                if ast[*yes].span.start <= pos && pos <= ast[*yes].span.end {
                    if let Some(c) = capture && ast[c.kind] == target {
                        *best = Some(c.span);
                    }
                    find_in_expr(ast, *yes, pos, target, best);
                }
                if ast[*no].span.start <= pos && pos <= ast[*no].span.end {
                    if let Some(c) = capture && ast[c.kind] == target {
                        *best = Some(c.span);
                    }
                    find_in_expr(ast, *no, pos, target, best);
                }
            }
            Expr::Match(scrut, _, motive, arms) => {
                find_in_expr(ast, *scrut, pos, target, best);
                if let Some(m) = motive {
                    find_in_expr(ast, *m, pos, target, best);
                }
                for arm in arms {
                    if arm.span.start <= pos && pos <= arm.span.end {
                        find_in_pat(ast, arm.kind.pat, target, best);
                        if let Some(ihs) = &arm.kind.ih {
                            for &ih in ihs {
                                find_in_pat(ast, ih, target, best);
                            }
                        }
                        find_in_expr(ast, arm.kind.body, pos, target, best);
                    }
                }
            }
            Expr::Corec { init, fields, .. } => {
                find_in_expr(ast, *init, pos, target, best);
                for f in fields {
                    find_in_expr(ast, f.kind.value, pos, target, best);
                }
            }
            Expr::Block(stmts, tail) => {
                for &sid in stmts {
                    let st = &ast[sid];
                    match &st.kind {
                        Stmt::Bind { name, ty, value, .. } => {
                            if let Some(t) = ty {
                                find_in_expr(ast, *t, pos, target, best);
                            }
                            find_in_expr(ast, *value, pos, target, best);
                            if st.span.start <= pos && ast[name.kind] == target {
                                // Only bind after the initializer expression (or on the binder name itself).
                                if pos <= name.span.end || pos >= st.span.end {
                                    *best = Some(name.span);
                                }
                            }
                        }
                        Stmt::Assign(lhs, rhs) => {
                            find_in_expr(ast, *lhs, pos, target, best);
                            find_in_expr(ast, *rhs, pos, target, best);
                        }
                        Stmt::Return(Some(e)) | Stmt::Eval(e) => {
                            find_in_expr(ast, *e, pos, target, best);
                        }
                        Stmt::While(c, b) => {
                            find_in_expr(ast, *c, pos, target, best);
                            find_in_expr(ast, *b, pos, target, best);
                        }
                        Stmt::For { iter, capture, body } => {
                            find_in_expr(ast, *iter, pos, target, best);
                            if ast[*body].span.start <= pos && pos <= ast[*body].span.end {
                                if ast[capture.kind] == target {
                                    *best = Some(capture.span);
                                }
                                find_in_expr(ast, *body, pos, target, best);
                            }
                        }
                        Stmt::Return(None) => {}
                    }
                }
                if let Some(t) = tail {
                    find_in_expr(ast, *t, pos, target, best);
                }
            }
            _ => {}
        }
    }

    visit_decls(ast, &ast.roots, pos, target)
}

/// Extract workspace roots from LSP `initialize` params.
pub fn extract_workspace_roots(params: &Value) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    if let Some(folders) = params.get("workspaceFolders").and_then(Value::as_array) {
        for f in folders {
            if let Some(uri) = f.get("uri").and_then(Value::as_str)
                && let Some(p) = path_from_uri(uri)
            {
                roots.push(p.canonicalize().unwrap_or(p));
            }
        }
    }
    if roots.is_empty()
        && let Some(uri) = params.get("rootUri").and_then(Value::as_str)
        && let Some(p) = path_from_uri(uri)
    {
        roots.push(p.canonicalize().unwrap_or(p));
    }
    if roots.is_empty()
        && let Some(path) = params.get("rootPath").and_then(Value::as_str)
    {
        let p = PathBuf::from(path);
        roots.push(p.canonicalize().unwrap_or(p));
    }
    roots
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn outline_nests_inductive_ctors_and_struct_fields() {
        let src = "\
inductive Color { Red, Blue }
struct Point { x: Nat, y: Nat }
namespace Math {
    fn double(n: Nat) -> Nat { n }
}
";
        let syms = document_symbols(src);
        assert_eq!(syms.len(), 3);
        assert_eq!(syms[0]["name"], "Color");
        assert_eq!(syms[0]["children"][0]["name"], "Red");
        assert_eq!(syms[0]["children"][1]["name"], "Blue");
        assert_eq!(syms[1]["name"], "Point");
        assert_eq!(syms[1]["children"][0]["name"], "x");
        assert_eq!(syms[2]["name"], "Math");
        assert_eq!(syms[2]["children"][0]["name"], "double");
    }

    #[test]
    fn type_head_strips_generics_and_module_prefix() {
        assert_eq!(type_head_name("Option<Nat>").as_deref(), Some("Option"));
        assert_eq!(type_head_name("std::core::option::Option<A>").as_deref(), Some("Option"));
        assert_eq!(type_head_name("Point").as_deref(), Some("Point"));
    }
}
