//! Navigation and search: document outline (`textDocument/documentSymbol`),
//! workspace symbol search (`workspace/symbol`), go to definition
//! (`textDocument/definition`), and find references (`textDocument/references`).
use crate::hover::path_at;
use crate::protocol::{path_from_uri, range, uri_from_path};
use heather_elab_v2_arena::{InfoItem, member_at};
use heather_k1_modules::{Symbol, editor::EditorSession};
use heather_syntax_v2::{Ast, DeclId, Expr, ExprId, Header, Item, Kind, PatId, Pattern, Span, Stmt, Surface, parse_file};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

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

type Tables = BTreeMap<(usize, u64), Arc<Vec<DeclEntry>>>;

/// All declarations, constructors and fields of a text, in its order. The last
/// answers are kept, because completion looks through every file there is.
pub fn collect_decls(source: &str) -> Arc<Vec<DeclEntry>> {
    static KNOWN: Mutex<Tables> = Mutex::new(Tables::new());
    let hash = (source.len(), BuildHasherDefault::<DefaultHasher>::default().hash_one(source));
    if let Some(found) = KNOWN.lock().unwrap().get(&hash) { return found.clone() }
    let ast = parse_file(source);
    let mut out = Vec::new();
    collect_decls_in(&ast, &ast.roots, "", &mut out);
    let out = Arc::new(out);
    let mut known = KNOWN.lock().unwrap();
    if known.len() >= 8192 { known.clear(); }
    known.insert(hash, out.clone());
    out
}

/// The declaration that a module gives a name. A constructor is there under
/// its own name and under that of its type.
fn declared(source: &str, name: &str) -> Option<DeclEntry> {
    let decls = collect_decls(source);
    let bare = |d: &DeclEntry| {
        let scope = d.qualified.strip_suffix(&d.name)?.strip_suffix("::")?.strip_suffix(d.owner.as_deref()?)?;
        Some(format!("{scope}{}", d.name))
    };
    decls.iter().find(|d| d.qualified == name)
        .or_else(|| decls.iter().find(|d| d.kind == SK_CONSTRUCTOR && bare(d).as_deref() == Some(name)))
        .cloned()
}

/// A test on one line, as in `test gcd(1071, 462) = 21`.
fn test_line(source: &str, start: u32, end: u32) -> String {
    let words: Vec<_> = source[start as usize..end as usize].split_whitespace().collect();
    let text = words.join(" ");
    if text.chars().count() > 80 { text.chars().take(79).chain(['…']).collect() } else { text }
}

/// The first few tests in a file whose claims mention this name.
pub fn tests_of(source: &str, name: &str) -> Vec<String> {
    if !source.contains("test") { return vec![] }
    let ast = parse_file(source);
    let about = |(id, d): (usize, &heather_syntax_v2::Node<heather_syntax_v2::Decl>)| match &d.kind.item {
        Item::Theorem(_, claim, _) if ast.is_test(DeclId(id as u32)) => {
            let span = ast[*claim].span;
            let mentions = ast.tokens.iter().any(|t| span.start <= t.span.start && t.span.end <= span.end && &source[t.span] == name);
            mentions.then(|| test_line(source, d.span.start, span.end))
        }
        _ => None,
    };
    ast.decls.iter().enumerate().filter_map(about).take(3).collect()
}

/// A file as the last check left it.
#[derive(Clone, Copy)]
pub struct View<'a> {
    pub path: &'a Path,
    pub source: &'a str,
    /// What the declaration at the cursor says about its parts.
    pub items: &'a [InfoItem],
    pub session: &'a EditorSession,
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
            // Nobody can name a test, so nobody looks for one either.
            Item::Theorem(..) if ast.is_test(id) => {}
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
            Item::Theorem(h, claim, _) if ast.is_test(id) => {
                let label = test_line(source, decl.span.start, ast[*claim].span.end);
                out.push(make_doc_symbol(source, &label, SK_FUNCTION, decl.span, h.name.span, Vec::new()));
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
        for decl in collect_decls(&text).iter().cloned() {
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

/// What an identifier at a cursor means, for `definition`, `references` and hover.
#[derive(Clone, Debug)]
pub enum Target {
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
        /// Where the declaration starts, below its comment.
        start: u32,
        qualified: String,
        short: String,
        kind: u8,
    },
}

impl Target {
    fn global(path: &Path, source: &str, decl: DeclEntry) -> Self {
        Self::Global { path: path.to_owned(), source: source.to_owned(), def_span: decl.name_span, start: decl.full_span.start,
            qualified: decl.qualified, short: decl.name, kind: decl.kind }
    }
}

/// Go to definition (`textDocument/definition`).
pub fn definition(view: View<'_>, pos: u32) -> Value {
    let Some(target) = resolve_target(view, pos) else { return Value::Null };
    let (current_path, source) = (view.path, view.source);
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
pub fn references(view: View<'_>, pos: u32, include_declaration: bool, open_docs: &BTreeMap<PathBuf, String>, workspace_roots: &[PathBuf]) -> Vec<Value> {
    let Some(target) = resolve_target(view, pos) else { return Vec::new() };
    let (current_path, source) = (view.path, view.source);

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
                if source[tok.span] != *name {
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
                        .iter()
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
                    if tok.kind == Kind::Ident && text.as_str()[tok.span] == *short {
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

pub fn resolve_target(view: View<'_>, pos: u32) -> Option<Target> {
    let View { path: current_path, source, items, session } = view;
    let ast = parse_file(source);
    let module = |name: &str| session.upstream_sources().iter().find(|src| src.name == name);
    let namespace = enclosing_namespace(&ast, pos).unwrap_or_default();
    let elsewhere = |found: Symbol| {
        let src = module(&found.module)?;
        Some(Target::global(&src.path, &src.text, declared(&src.text, &found.name)?))
    };
    let here = |name: &str| {
        let mut scope = namespace.as_str();
        loop {
            if let Some(decl) = declared(source, &format!("{scope}{name}")) { return Some(decl) }
            let outer = scope.strip_suffix("::")?;
            scope = &scope[..outer.rfind("::").map_or(0, |i| i + 2)];
        }
    };

    // An import names a file, or some of its declarations.
    let imports = session.direct_import_targets();
    if let Some((name, span, path)) = imports.iter().find(|(_, span, _)| span.start <= pos && pos <= span.end) {
        let chosen = ast.selections.iter().filter(|(id, _)| ast[*id].span == *span).flat_map(|(_, names)| names)
            .find(|name| name.span.start <= pos && pos <= name.span.end);
        if let Some(chosen) = chosen && let Some(src) = module(name) && let Some(decl) = declared(&src.text, ast[chosen.kind]) {
            return Some(Target::global(&src.path, &src.text, decl))
        }
        return Some(Target::File(path.clone()))
    }

    // The elaborator knows the type of a receiver, and so what `member` is.
    if let Some(member) = dot_member_at(source, pos) {
        let (id, name) = member_at(items, pos)?;
        let owner = match session.slot(id) {
            Some(found) => elsewhere(found)?,
            None => Target::global(current_path, source, declared(source, name)?),
        };
        let Target::Global { path, source, qualified, short, .. } = &owner else { return None };
        let field = declared(source, &format!("{qualified}::{member}")).filter(|_| *short != member);
        return Some(field.map_or_else(|| owner.clone(), |decl| Target::global(path, source, decl)))
    }

    let full = path_at(source, pos)?;
    let own = here(&full);
    // A pattern binds a name, unless it is that of a constructor.
    let constructs = |target: &Target| matches!(target, Target::Global { kind: SK_CONSTRUCTOR, .. });
    if !full.contains("::") && let Some((decl_span, def_span)) = find_local_binder(&ast, pos, &full) {
        let own = own.map(|decl| Target::global(current_path, source, decl));
        let named = own.or_else(|| elsewhere(session.imported(&full, &namespace)?)).filter(constructs);
        // `Nat` is built in, so nothing declares this constructor.
        if full == "Zero" { return named }
        return named.or(Some(Target::Local { decl_span, def_span, name: full }))
    }
    if let Some(decl) = own { return Some(Target::global(current_path, source, decl)) }
    elsewhere(session.imported(&full, &namespace)?)
}

fn dot_member_at(source: &str, pos: u32) -> Option<String> {
    let idx = (pos as usize).min(source.len());
    let is_ident = crate::complete::is_ident_char;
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
        Some(member.to_owned())
    } else {
        None
    }
}

/// The last part of the type constructor of a printed type such as
/// `Option<Nat>` or `std::core::option::Option<A>`.
pub fn type_head_name(ty: &str) -> Option<String> {
    let s = ty.trim();
    let end = s.find(|c: char| !c.is_alphanumeric() && c != '_' && c != ':').unwrap_or(s.len());
    let short = s[..end].trim_matches(':').rsplit("::").next()?;
    (!short.is_empty()).then(|| short.to_owned())
}

fn enclosing_namespace(ast: &Ast<'_>, pos: u32) -> Option<String> {
    fn walk(ast: &Ast<'_>, roots: &[DeclId], pos: u32, prefix: &str) -> Option<String> {
        for &id in roots {
            let sp = ast[id].span;
            if sp.start <= pos
                && pos <= sp.end
                && let Item::Namespace(ns, children) = &ast[id].kind.item
            {
                let ns_name = ast[ns.kind];
                let next = if ns_name == "section" {
                    prefix.to_owned()
                } else {
                    format!("{prefix}{ns_name}::")
                };
                return walk(ast, children, pos, &next).or(Some(next));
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
            Pattern::Wild | Pattern::Nat(_) | Pattern::Rest => {}
            Pattern::Field(_, p) => find_in_pat(ast, *p, target, best),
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
            Expr::Format(values, _) => {
                for &(_, x) in values {
                    find_in_expr(ast, x, pos, target, best);
                }
            }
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
