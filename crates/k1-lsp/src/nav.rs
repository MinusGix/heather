//! Navigation and search: document outline (`textDocument/documentSymbol`),
//! workspace symbol search (`workspace/symbol`), go to definition
//! (`textDocument/definition`), and find references (`textDocument/references`).
use crate::hover::path_at;
use crate::protocol::{path_from_uri, range, uri_from_path};
use heather_elab_v2_arena::{InfoItem, global_at, local_def_at, member_info_at};
use heather_k1_modules::{Symbol, editor::EditorSession, files::Roots};
use heather_k1_refactor::{
    FindOptions, PrecomputedInfo, RenameOptions, TargetSpec, WorkspaceSnapshot, find_usages,
    plan_rename, prepare_rename as refactor_prepare_rename,
};
use heather_syntax_v2::{Ast, DeclId, Expr, ExprId, Header, Item, PatId, Pattern, Span, Stmt, Surface, parse_file};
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
    pub private: bool,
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

/// Like [`declared`], also mapping a struct's synthetic `Owner::mk` constructor
/// back to the `Owner` struct declaration.
fn declared_or_ctor(source: &str, name: &str) -> Option<DeclEntry> {
    declared(source, name).or_else(|| {
        let owner = name.strip_suffix("::mk")?;
        declared(source, owner)
    })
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

fn is_private_decl(ast: &Ast<'_>, id: DeclId) -> bool {
    matches!(ast.modifier(id), Some("priv" | "test"))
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
                let private = is_private_decl(ast, id);
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner,
                    kind,
                    full_span: decl.span,
                    name_span: h.name.span,
                    private,
                });
            }
            Item::Theorem(h, _, _) => {
                let qual = header_qualifier(ast, h);
                let name = ast[h.name.kind];
                let qualified = format!("{scope}{qual}{name}");
                let private = is_private_decl(ast, id);
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_FUNCTION,
                    full_span: decl.span,
                    name_span: h.name.span,
                    private,
                });
            }
            Item::Axiom(h, _) => {
                let qual = header_qualifier(ast, h);
                let name = ast[h.name.kind];
                let qualified = format!("{scope}{qual}{name}");
                let private = is_private_decl(ast, id);
                out.push(DeclEntry {
                    name: name.to_owned(),
                    qualified,
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_CONSTANT,
                    full_span: decl.span,
                    name_span: h.name.span,
                    private,
                });
            }
            Item::Inductive(h, _, ctors) => {
                let qual = header_qualifier(ast, h);
                let ty_name = ast[h.name.kind];
                let ty_qual = format!("{scope}{qual}{ty_name}");
                let private = is_private_decl(ast, id);
                out.push(DeclEntry {
                    name: ty_name.to_owned(),
                    qualified: ty_qual.clone(),
                    owner: qual.strip_suffix("::").map(str::to_owned),
                    kind: SK_ENUM,
                    full_span: decl.span,
                    name_span: h.name.span,
                    private,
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
                        private,
                    });
                }
            }
            Item::Struct(h, _, fields) | Item::Coinductive(h, _, fields) => {
                let qual = header_qualifier(ast, h);
                let ty_name = ast[h.name.kind];
                let ty_qual = format!("{scope}{qual}{ty_name}");
                let private = is_private_decl(ast, id);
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
                    private,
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
                        private,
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

fn build_snapshot(
    view: View<'_>,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    file_roots: Option<&Roots>,
    cache: &Path,
    library_dir: Option<&Path>,
) -> Result<WorkspaceSnapshot, String> {
    let mut overlays = open_docs.clone();
    overlays.insert(view.path.to_path_buf(), view.source.to_owned());
    let roots = if let Some(r) = file_roots {
        r.clone()
    } else {
        let start = workspace_roots
            .first()
            .cloned()
            .or_else(|| view.path.parent().map(Path::to_owned))
            .unwrap_or_else(|| PathBuf::from("."));
        let lib = library_dir
            .map(Path::to_owned)
            .ok_or_else(String::new);
        Roots::new(&start, &lib).unwrap_or_else(|_| Roots::from(start.as_path()))
    };
    let mut extra = workspace_roots.to_vec();
    if let Some(parent) = view.path.parent() {
        extra.push(parent.to_path_buf());
    }
    WorkspaceSnapshot::load(roots, cache.to_path_buf(), overlays, &extra).map_err(|e| e.to_string())
}

fn precomputed_for<'a>(view: View<'a>, mod_name: &'a str) -> PrecomputedInfo<'a> {
    PrecomputedInfo {
        path: view.path,
        items: view.items,
        slots: view.session.slots(),
        module_name: mod_name,
    }
}

/// Find references (`textDocument/references`), exact cross-file usages via
/// `heather-k1-refactor`, sorted deterministically.
#[allow(clippy::too_many_arguments)]
pub fn references_with_context(
    view: View<'_>,
    pos: u32,
    include_declaration: bool,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    file_roots: Option<&Roots>,
    cache: &Path,
    library_dir: Option<&Path>,
) -> Vec<Value> {
    let Ok(mut snap) = build_snapshot(view, open_docs, workspace_roots, file_roots, cache, library_dir) else {
        return Vec::new();
    };
    let mod_name = view
        .session
        .module_name()
        .map(str::to_owned)
        .unwrap_or_else(|| snap.roots.module_name(view.path));
    let pre = precomputed_for(view, &mod_name);
    let spec = TargetSpec::ByteOffset {
        path: view.path.to_path_buf(),
        offset: pos,
    };
    let opts = FindOptions {
        include_declaration,
        allow_errors: true,
    };
    let Ok(report) = find_usages(&mut snap, &spec, &opts, Some(pre)) else {
        return Vec::new();
    };
    let mut results: Vec<(String, u32, u32, Value)> = Vec::new();
    for u in report.usages {
        let Some(text) = snap.file_text(&u.path) else { continue };
        let uri = uri_from_path(&u.path);
        results.push((
            uri.clone(),
            u.span.start,
            u.span.end,
            json!({ "uri": uri, "range": range(text, u.span) }),
        ));
    }
    results.sort_by(|a, b| (&a.0, a.1, a.2).cmp(&(&b.0, b.1, b.2)));
    results.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1 && a.2 == b.2);
    results.into_iter().map(|(_, _, _, v)| v).collect()
}

/// Convenience wrapper for `references_with_context` using a scratch cache.
pub fn references(
    view: View<'_>,
    pos: u32,
    include_declaration: bool,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
) -> Vec<Value> {
    let cache = std::env::temp_dir().join(format!("heather-lsp-ref-{}", std::process::id()));
    let _ = fs::create_dir_all(&cache);
    references_with_context(view, pos, include_declaration, open_docs, workspace_roots, None, &cache, None)
}

/// Prepare rename (`textDocument/prepareRename`): returns `{ range, placeholder }`
/// or `Value::Null` when the cursor is not on a renameable symbol.
#[allow(clippy::too_many_arguments)]
pub fn prepare_rename(
    view: View<'_>,
    pos: u32,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    file_roots: Option<&Roots>,
    cache: &Path,
    library_dir: Option<&Path>,
) -> Value {
    let Ok(mut snap) = build_snapshot(view, open_docs, workspace_roots, file_roots, cache, library_dir) else {
        return Value::Null;
    };
    let mod_name = view
        .session
        .module_name()
        .map(str::to_owned)
        .unwrap_or_else(|| snap.roots.module_name(view.path));
    let pre = precomputed_for(view, &mod_name);
    let spec = TargetSpec::ByteOffset {
        path: view.path.to_path_buf(),
        offset: pos,
    };
    match refactor_prepare_rename(&mut snap, &spec, true, Some(pre)) {
        Ok(Some(prep)) => json!({
            "range": range(view.source, prep.span),
            "placeholder": prep.placeholder,
        }),
        _ => Value::Null,
    }
}

/// Rename symbol (`textDocument/rename`): returns an LSP `WorkspaceEdit` (`{ changes }`)
/// or an error message. Typing `Ns::new_name` triggers a namespace move.
#[allow(clippy::too_many_arguments)]
pub fn rename(
    view: View<'_>,
    pos: u32,
    new_name: &str,
    open_docs: &BTreeMap<PathBuf, String>,
    workspace_roots: &[PathBuf],
    file_roots: Option<&Roots>,
    cache: &Path,
    library_dir: Option<&Path>,
) -> Result<Value, String> {
    let mut snap = build_snapshot(view, open_docs, workspace_roots, file_roots, cache, library_dir)?;
    let mod_name = view
        .session
        .module_name()
        .map(str::to_owned)
        .unwrap_or_else(|| snap.roots.module_name(view.path));
    let pre = precomputed_for(view, &mod_name);
    let spec = TargetSpec::ByteOffset {
        path: view.path.to_path_buf(),
        offset: pos,
    };
    let opts = RenameOptions::default();
    let plan = plan_rename(&mut snap, &spec, new_name, &opts, Some(pre))
        .map_err(|e| e.to_string())?;
    let mut changes = serde_json::Map::new();
    for (path, edits) in &plan.edits {
        let Some(text) = snap.file_text(path) else { continue };
        let uri = uri_from_path(path);
        let lsp_edits: Vec<Value> = edits
            .iter()
            .map(|e| {
                json!({
                    "range": range(text, e.span),
                    "newText": e.new_text,
                })
            })
            .collect();
        changes.insert(uri, Value::Array(lsp_edits));
    }
    Ok(json!({ "changes": changes }))
}

pub fn resolve_target(view: View<'_>, pos: u32) -> Option<Target> {
    let View { path: current_path, source, items, session } = view;
    let ast = parse_file(source);
    let module = |name: &str| session.upstream_sources().iter().find(|src| src.name == name);
    let namespace = enclosing_namespace(&ast, pos).unwrap_or_default();
    let elsewhere = |found: Symbol| {
        let src = module(&found.module)?;
        Some(Target::global(&src.path, &src.text, declared_or_ctor(&src.text, &found.name)?))
    };
    let resolve_slot = |id: u32, name: &str| -> Option<Target> {
        match session.slot(id) {
            Some(found) => elsewhere(found),
            None => Some(Target::global(current_path, source, declared_or_ctor(source, name)?)),
        }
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

    // 1. Exact member info recorded by the elaborator (dot methods, dot fields,
    //    struct literal/pattern/corec/designation fields).
    if let Some((id, name, span)) = member_info_at(items, pos) {
        let member = source.get(span.start as usize..span.end as usize)?;
        let owner = resolve_slot(id, name)?;
        let Target::Global { path, source: owner_src, qualified, short, kind, .. } = &owner else { return None };
        let field = (matches!(*kind, SK_STRUCT | SK_INTERFACE) || *short != member)
            .then(|| declared(owner_src, &format!("{qualified}::{member}")))
            .flatten();
        return Some(field.map_or_else(|| owner.clone(), |decl| Target::global(path, owner_src, decl)));
    }
    // Never mis-resolve an unresolved dot-member to a local or top-level of the same name.
    if dot_member_at(source, pos).is_some() {
        return None;
    }

    // 2. Exact local variable reference or binder recorded by the elaborator.
    if let Some(def_span) = local_def_at(items, pos) {
        let name = source.get(def_span.start as usize..def_span.end as usize)?.to_owned();
        let decl_span = enclosing_scope_span(&ast, def_span);
        return Some(Target::Local { decl_span, def_span, name });
    }

    // 3. Exact global symbol reference recorded by the elaborator.
    if let Some((id, name, _)) = global_at(items, pos)
        && let Some(target) = resolve_slot(id, name)
    {
        return Some(target);
    }

    // 4. Cursor directly on a declaration, constructor, or field name in this file.
    if let Some(decl) = collect_decls(source)
        .iter()
        .find(|d| d.name_span.start <= pos && pos <= d.name_span.end)
        .cloned()
    {
        return Some(Target::global(current_path, source, decl));
    }

    // 5. Fallback when elaboration failed before reaching `pos` or had no info
    //    (e.g. cursor in a section header or broken expression).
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
    let end = s.find(|c: char| !heather_syntax_v2::in_name(c) && c != ':').unwrap_or(s.len());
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

/// The declaration (or section/namespace) span that owns a local binder at `def_span`.
fn enclosing_scope_span(ast: &Ast<'_>, def_span: Span) -> Span {
    for s in &ast.syntax {
        if let Surface::Section(ns_id, params) = s
            && params.iter().any(|p| p.kind.name.span == def_span)
        {
            return ast[*ns_id].span;
        }
    }
    fn walk(ast: &Ast<'_>, roots: &[DeclId], def_span: Span) -> Option<Span> {
        for &id in roots {
            let sp = ast[id].span;
            if def_span.start < sp.start || def_span.end > sp.end {
                continue;
            }
            match &ast[id].kind.item {
                Item::Namespace(_, children) | Item::Mutual(children) => {
                    if let Some(inner) = walk(ast, children, def_span) {
                        return Some(inner);
                    }
                }
                _ => return Some(sp),
            }
        }
        None
    }
    walk(ast, &ast.roots, def_span).unwrap_or(def_span)
}

/// Find the innermost local binder named `target` in scope at `pos`.
fn find_local_binder(ast: &Ast<'_>, pos: u32, target: &str) -> Option<(Span, Span)> {
    fn section_params<'a>(ast: &'a Ast<'_>, id: DeclId) -> &'a [heather_syntax_v2::Node<heather_syntax_v2::Param>] {
        ast.syntax
            .iter()
            .find_map(|s| match s {
                Surface::Section(d, ps) if *d == id => Some(ps.as_slice()),
                _ => None,
            })
            .unwrap_or(&[])
    }

    fn scan_params(
        ast: &Ast<'_>,
        params: &[heather_syntax_v2::Node<heather_syntax_v2::Param>],
        pos: u32,
        target: &str,
        best: &mut Option<(Span, Span)>,
        scope_span: Span,
    ) {
        for p in params {
            // Check parameter type BEFORE binding `p` so `x: T(x)` refers to outer `x`.
            find_in_expr(ast, p.kind.ty, pos, target, best, scope_span);
            if ast[p.kind.name.kind] == target && p.kind.name.span.start <= pos {
                *best = Some((scope_span, p.kind.name.span));
            }
        }
    }

    fn visit_decls(
        ast: &Ast<'_>,
        roots: &[DeclId],
        pos: u32,
        target: &str,
        inherited: Option<(Span, Span)>,
    ) -> Option<(Span, Span)> {
        for &id in roots {
            let decl = &ast[id];
            if pos < decl.span.start || pos > decl.span.end {
                continue;
            }
            match &decl.kind.item {
                Item::Namespace(_, children) => {
                    let mut best = inherited;
                    let params = section_params(ast, id);
                    scan_params(ast, params, pos, target, &mut best, decl.span);
                    if let Some(found) = visit_decls(ast, children, pos, target, best) {
                        return Some(found);
                    }
                    return best;
                }
                Item::Mutual(children) => {
                    if let Some(found) = visit_decls(ast, children, pos, target, inherited) {
                        return Some(found);
                    }
                }
                Item::Fn(h, ty, body) | Item::Theorem(h, ty, body) => {
                    let mut best = inherited;
                    scan_params(ast, &h.params, pos, target, &mut best, decl.span);
                    if ast[*ty].span.start <= pos && pos <= ast[*ty].span.end {
                        find_in_expr(ast, *ty, pos, target, &mut best, decl.span);
                    }
                    if ast[*body].span.start <= pos && pos <= ast[*body].span.end {
                        find_in_expr(ast, *body, pos, target, &mut best, decl.span);
                    }
                    return best;
                }
                Item::Axiom(h, ty) => {
                    let mut best = inherited;
                    scan_params(ast, &h.params, pos, target, &mut best, decl.span);
                    if ast[*ty].span.start <= pos && pos <= ast[*ty].span.end {
                        find_in_expr(ast, *ty, pos, target, &mut best, decl.span);
                    }
                    return best;
                }
                Item::Struct(h, sort, fields) | Item::Coinductive(h, sort, fields) => {
                    let mut best = inherited;
                    scan_params(ast, &h.params, pos, target, &mut best, decl.span);
                    if let Some(s) = sort
                        && ast[*s].span.start <= pos && pos <= ast[*s].span.end
                    {
                        find_in_expr(ast, *s, pos, target, &mut best, decl.span);
                    }
                    for f in fields {
                        if f.span.start <= pos && pos <= f.span.end {
                            find_in_expr(ast, f.kind.value, pos, target, &mut best, decl.span);
                        }
                        if let Ok(j) = ast.defaults.binary_search_by_key(&f.kind.value.0, |x| x.0.0) {
                            let def_expr = ast.defaults[j].1;
                            if ast[def_expr].span.start <= pos && pos <= ast[def_expr].span.end {
                                find_in_expr(ast, def_expr, pos, target, &mut best, decl.span);
                            }
                        }
                        // Earlier fields are in scope in later dependent field types.
                        if ast[f.kind.name.kind] == target && pos > f.kind.name.span.end {
                            best = Some((decl.span, f.kind.name.span));
                        }
                    }
                    return best;
                }
                Item::Inductive(h, sort, ctors) => {
                    let mut best = inherited;
                    scan_params(ast, &h.params, pos, target, &mut best, decl.span);
                    if let Some(s) = sort
                        && ast[*s].span.start <= pos && pos <= ast[*s].span.end
                    {
                        find_in_expr(ast, *s, pos, target, &mut best, decl.span);
                    }
                    for c in ctors {
                        if c.span.start <= pos && pos <= c.span.end {
                            scan_params(ast, &c.kind.params, pos, target, &mut best, decl.span);
                            if let Some(res) = c.kind.result
                                && ast[res].span.start <= pos && pos <= ast[res].span.end
                            {
                                find_in_expr(ast, res, pos, target, &mut best, decl.span);
                            }
                        }
                    }
                    return best;
                }
                _ => {}
            }
        }
        None
    }

    fn find_in_pat(ast: &Ast<'_>, pat: PatId, target: &str, best: &mut Option<(Span, Span)>, scope_span: Span) {
        match &ast[pat].kind {
            Pattern::Wild | Pattern::Nat(_) | Pattern::Rest => {}
            Pattern::Field(_, p) => find_in_pat(ast, *p, target, best, scope_span),
            Pattern::Path(parts, args) => {
                if args.is_none() && parts.len() == 1 && ast[parts[0].kind] == target {
                    *best = Some((scope_span, parts[0].span));
                }
                if let Some(args) = args {
                    for &a in args {
                        find_in_pat(ast, a, target, best, scope_span);
                    }
                }
            }
            Pattern::Tuple(ps) => {
                for &p in ps {
                    find_in_pat(ast, p, target, best, scope_span);
                }
            }
        }
    }

    fn find_in_expr(ast: &Ast<'_>, id: ExprId, pos: u32, target: &str, best: &mut Option<(Span, Span)>, scope_span: Span) {
        let node = &ast[id];
        if pos < node.span.start || pos > node.span.end {
            return;
        }
        match &node.kind {
            Expr::Group(e)
            | Expr::Unary(_, e)
            | Expr::Project(e, _)
            | Expr::Try(e)
            | Expr::By(e)
            | Expr::Within(e)
            | Expr::Ranged(e) => {
                find_in_expr(ast, *e, pos, target, best, scope_span);
            }
            Expr::Sort(Some(e)) => find_in_expr(ast, *e, pos, target, best, scope_span),
            Expr::Format(values, _) => {
                for &(_, x) in values {
                    find_in_expr(ast, x, pos, target, best, scope_span);
                }
            }
            Expr::Tuple(xs) => {
                for &x in xs {
                    find_in_expr(ast, x, pos, target, best, scope_span);
                }
            }
            Expr::Binary(_, a, b) => {
                find_in_expr(ast, *a, pos, target, best, scope_span);
                find_in_expr(ast, *b, pos, target, best, scope_span);
            }
            Expr::Lambda(params, body) => {
                for p in params {
                    find_in_expr(ast, p.kind.ty, pos, target, best, scope_span);
                    if ast[p.kind.name.kind] == target && p.kind.name.span.start <= pos {
                        *best = Some((scope_span, p.kind.name.span));
                    }
                }
                find_in_expr(ast, *body, pos, target, best, scope_span);
            }
            Expr::Call(f, args) | Expr::Generic(f, args, _) => {
                find_in_expr(ast, *f, pos, target, best, scope_span);
                for a in args {
                    find_in_expr(ast, a.kind.value, pos, target, best, scope_span);
                }
            }
            Expr::Universes(f, us) => {
                find_in_expr(ast, *f, pos, target, best, scope_span);
                for &u in us {
                    find_in_expr(ast, u, pos, target, best, scope_span);
                }
            }
            Expr::If { cond, capture, yes, no } => {
                find_in_expr(ast, *cond, pos, target, best, scope_span);
                if ast[*yes].span.start <= pos && pos <= ast[*yes].span.end {
                    if let Some(c) = capture && ast[c.kind] == target {
                        *best = Some((scope_span, c.span));
                    }
                    find_in_expr(ast, *yes, pos, target, best, scope_span);
                }
                if ast[*no].span.start <= pos && pos <= ast[*no].span.end {
                    if let Some(c) = capture && ast[c.kind] == target {
                        *best = Some((scope_span, c.span));
                    }
                    find_in_expr(ast, *no, pos, target, best, scope_span);
                }
            }
            Expr::Match(scrut, _, motive, arms) => {
                find_in_expr(ast, *scrut, pos, target, best, scope_span);
                if let Some(m) = motive {
                    find_in_expr(ast, *m, pos, target, best, scope_span);
                }
                for arm in arms {
                    if arm.span.start <= pos && pos <= arm.span.end {
                        if let Some(eq) = ast.equation(id) && ast[eq.kind] == target {
                            *best = Some((scope_span, eq.span));
                        }
                        find_in_pat(ast, arm.kind.pat, target, best, scope_span);
                        if let Some(ihs) = &arm.kind.ih {
                            for &ih in ihs {
                                find_in_pat(ast, ih, target, best, scope_span);
                            }
                        }
                        find_in_expr(ast, arm.kind.body, pos, target, best, scope_span);
                    }
                }
            }
            Expr::Corec { init, fields, .. } => {
                find_in_expr(ast, *init, pos, target, best, scope_span);
                for f in fields {
                    find_in_expr(ast, f.kind.value, pos, target, best, scope_span);
                }
            }
            Expr::Block(stmts, tail) => {
                for &sid in stmts {
                    let mut cur = sid;
                    while let Stmt::Defer(inner) = ast[cur].kind {
                        cur = inner;
                    }
                    let st = &ast[cur];
                    match &st.kind {
                        Stmt::Bind { name, ty, value, .. } => {
                            if let Some(t) = ty {
                                find_in_expr(ast, *t, pos, target, best, scope_span);
                            }
                            find_in_expr(ast, *value, pos, target, best, scope_span);
                            if ast[name.kind] == target
                                && ((name.span.start <= pos && pos <= name.span.end) || pos >= st.span.end)
                            {
                                *best = Some((scope_span, name.span));
                            }
                        }
                        Stmt::Assign(lhs, rhs) => {
                            find_in_expr(ast, *lhs, pos, target, best, scope_span);
                            find_in_expr(ast, *rhs, pos, target, best, scope_span);
                        }
                        Stmt::Return(Some(e)) | Stmt::Eval(e) => {
                            find_in_expr(ast, *e, pos, target, best, scope_span);
                        }
                        Stmt::While(c, b) => {
                            find_in_expr(ast, *c, pos, target, best, scope_span);
                            find_in_expr(ast, *b, pos, target, best, scope_span);
                        }
                        Stmt::For { iter, capture, body } => {
                            find_in_expr(ast, *iter, pos, target, best, scope_span);
                            if ast[*body].span.start <= pos && pos <= ast[*body].span.end {
                                if ast[capture.kind] == target {
                                    *best = Some((scope_span, capture.span));
                                }
                                find_in_expr(ast, *body, pos, target, best, scope_span);
                            }
                        }
                        Stmt::Return(None) | Stmt::Defer(_) => {}
                    }
                }
                if let Some(t) = tail {
                    find_in_expr(ast, *t, pos, target, best, scope_span);
                }
            }
            _ => {}
        }
    }

    visit_decls(ast, &ast.roots, pos, target, None)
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
    fn outline_and_scope_handle_nested_namespace_paths() {
        let src = "namespace A::B::C {\n    fn double(n: Nat) -> Nat { n }\n}\n";
        let syms = document_symbols(src);
        assert_eq!(syms.len(), 1);
        assert_eq!(syms[0]["name"], "A");
        assert_eq!(syms[0]["children"][0]["name"], "B");
        assert_eq!(syms[0]["children"][0]["children"][0]["name"], "C");
        assert_eq!(syms[0]["children"][0]["children"][0]["children"][0]["name"], "double");
        let ast = parse_file(src);
        let pos = src.find("double").unwrap() as u32;
        assert_eq!(enclosing_namespace(&ast, pos).as_deref(), Some("A::B::C::"));
    }

    #[test]
    fn type_head_strips_generics_and_module_prefix() {
        assert_eq!(type_head_name("Option<Nat>").as_deref(), Some("Option"));
        assert_eq!(type_head_name("std::core::option::Option<A>").as_deref(), Some("Option"));
        assert_eq!(type_head_name("Point").as_deref(), Some("Point"));
    }

    fn checked_session(label: &str, files: &[(&str, &str)], main: &str) -> (PathBuf, PathBuf, EditorSession, String) {
        let dir = std::env::temp_dir().join(format!("heather-k1-lsp-nav-{label}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let cache = dir.join("cache");
        for (name, body) in files {
            fs::write(dir.join(name), body).unwrap();
        }
        let main_path = dir.join(main);
        let text = fs::read_to_string(&main_path).unwrap();
        let roots = heather_k1_modules::files::Roots::from(&dir);
        let mut session = EditorSession::default();
        let res = session.check(
            &cache,
            &main_path,
            &text,
            &roots,
            &BTreeMap::new(),
            &BTreeSet::new(),
            &heather_k1_modules::editor::CheckControl::default(),
            &mut |_| {},
        );
        assert!(res.diagnostics.is_empty(), "unexpected diagnostics: {:?}", res.diagnostics);
        (dir, main_path, session, text)
    }

    fn pos_of(src: &str, needle: &str, nth: usize) -> u32 {
        src.match_indices(needle)
            .nth(nth)
            .unwrap_or_else(|| panic!("missing occurrence {nth} of `{needle}`"))
            .0 as u32
    }

    #[test]
    fn definition_finds_quantifier_struct_inductive_and_section_binders() {
        let src = "\
struct Boxed<A> { val: A }
inductive Maybe<T> { Nothing, Just(item: T) }
coinductive Stream<S> { head: S, tail: Stream<S> }
theorem quant(h: ∀ e: Nat, e == e): ∀ m: Nat, m == m {
    λ m => h(m)
}
namespace Sec<K>(d: K -> Sort) {
    fn first(x: K) -> K { x }
    theorem second(x: K, p: d(x)): d(x) { p }
}
";
        let (dir, path, mut session, text) = checked_session("binders", &[("main.hthr", src)], "main.hthr");
        let stop = heather_k1_modules::editor::Stop::default();

        let check_def = |session: &mut EditorSession, use_pos: u32, expected_def_pos: u32, label: &str| {
            let items = session.info_at(&text, use_pos, &stop);
            let view = View { path: &path, source: &text, items: &items, session };
            let def = definition(view, use_pos);
            let want = range(&text, Span { start: expected_def_pos, end: expected_def_pos + 1 });
            assert_eq!(def["range"], want, "wrong definition for {label}: {def}");
        };

        // struct param A
        check_def(&mut session, pos_of(&text, "val: A", 0) + 5, pos_of(&text, "<A>", 0) + 1, "struct param A");
        // inductive param T
        check_def(&mut session, pos_of(&text, "item: T", 0) + 6, pos_of(&text, "<T>", 0) + 1, "inductive param T");
        // coinductive param S
        check_def(&mut session, pos_of(&text, "head: S", 0) + 6, pos_of(&text, "<S>", 0) + 1, "coinductive param S");
        // ∀ binder inside parameter type `h: ∀ e: Nat, e == e`
        check_def(&mut session, pos_of(&text, "e == e", 0), pos_of(&text, "∀ e: Nat", 0) + "∀ ".len() as u32, "param-type forall e");
        // ∀ binder in return type `∀ m: Nat, m == m`
        check_def(&mut session, pos_of(&text, "m == m", 0), pos_of(&text, "∀ m: Nat", 0) + "∀ ".len() as u32, "return-type forall m");
        // section param K in member fn and in section param `d: K -> Sort`
        check_def(&mut session, pos_of(&text, "x: K", 0) + 3, pos_of(&text, "<K>", 0) + 1, "section param K in fn");
        check_def(&mut session, pos_of(&text, "d: K -> Sort", 0) + 3, pos_of(&text, "<K>", 0) + 1, "section param K in header");
        // section param d in member theorem
        check_def(&mut session, pos_of(&text, "p: d(x)", 0) + 3, pos_of(&text, "d: K -> Sort", 0), "section param d in theorem");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn local_references_respect_shadowing_and_dot_fields() {
        let src = "\
struct Point { x: Nat, y: Nat }
fn demo(p: Point, x: Nat) -> Nat {
    let q := Point { x: x, y: p.x };
    let inner := {
        let x := q.x;
        x
    };
    x + inner
}
";
        let (dir, path, mut session, text) = checked_session("local-refs", &[("main.hthr", src)], "main.hthr");
        let stop = heather_k1_modules::editor::Stop::default();
        let open = BTreeMap::from([(path.clone(), text.clone())]);

        // References for outer parameter `x` (param + value in `x: x` + `x + inner`).
        // Must NOT include `Point.x`, `x:` field label, `p.x`, `q.x`, inner `let x`, or inner tail `x`!
        let outer_param = pos_of(&text, "x: Nat)", 0);
        let items = session.info_at(&text, outer_param, &stop);
        let view = View { path: &path, source: &text, items: &items, session: &session };
        let outer_refs = references(view, outer_param, true, &open, std::slice::from_ref(&dir));
        let outer_lines_cols: Vec<(u64, u64)> = outer_refs
            .iter()
            .map(|r| (r["range"]["start"]["line"].as_u64().unwrap(), r["range"]["start"]["character"].as_u64().unwrap()))
            .collect();
        let want_outer: Vec<(u64, u64)> = [
            outer_param,
            pos_of(&text, "x: x", 0) + 3,
            pos_of(&text, "x + inner", 0),
        ]
        .into_iter()
        .map(|p| {
            let r = range(&text, Span { start: p, end: p + 1 });
            (r["start"]["line"].as_u64().unwrap(), r["start"]["character"].as_u64().unwrap())
        })
        .collect();
        assert_eq!(outer_lines_cols, want_outer, "outer x refs: {outer_refs:#?}");

        // References for inner shadowed `let x := q.x; x` (must be ONLY those 2).
        let inner_def = pos_of(&text, "let x := q.x", 0) + 4;
        let inner_use = pos_of(&text, "        x\n", 0) + 8;
        let inner_refs = references(view, inner_use, true, &open, std::slice::from_ref(&dir));
        let inner_lines_cols: Vec<(u64, u64)> = inner_refs
            .iter()
            .map(|r| (r["range"]["start"]["line"].as_u64().unwrap(), r["range"]["start"]["character"].as_u64().unwrap()))
            .collect();
        let want_inner: Vec<(u64, u64)> = [inner_def, inner_use]
            .into_iter()
            .map(|p| {
                let r = range(&text, Span { start: p, end: p + 1 });
                (r["start"]["line"].as_u64().unwrap(), r["start"]["character"].as_u64().unwrap())
            })
            .collect();
        assert_eq!(inner_lines_cols, want_inner, "inner x refs: {inner_refs:#?}");

        // Go-to-def on struct literal field label `x:` jumps to `Point`'s field `x`.
        let field_label_pos = pos_of(&text, "x: x", 0);
        let field_def = definition(view, field_label_pos);
        let want_field = range(&text, Span { start: pos_of(&text, "x: Nat,", 0), end: pos_of(&text, "x: Nat,", 0) + 1 });
        assert_eq!(field_def["range"], want_field, "struct literal field label def: {field_def}");

        let _ = fs::remove_dir_all(&dir);
    }
}
