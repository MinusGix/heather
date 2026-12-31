//! Target addressing (`file:line:col`, byte offset, or `Symbol::path` with
//! optional `--in` filter) and `prepare_rename` support.
use crate::workspace::{
    DeclInfo, FileEntry, WorkspaceSnapshot, byte_to_line_col, canonical_or_raw, line_col_to_byte,
};
use crate::{DeclKind, PrepareRename, RefactorError, ResolvedTarget, TargetSpec};
use heather_elab_v2_arena::{InfoItem, global_at, local_def_at, member_info_at};
use heather_k1_modules::Symbol;
use heather_k1_modules::editor::{Stop, collect_file_symbols};
use heather_k1_modules::files;
use heather_syntax_v2::{Ast, DeclId, Expr, ExprId, Item, PatId, Pattern, Span, Stmt, Surface, parse_file};
use std::path::{Path, PathBuf};

/// Optional pre-computed elaboration info for the current document (e.g. from
/// an LSP `EditorSession`), avoiding redundant elaboration on interactive queries.
#[derive(Clone, Copy)]
pub struct PrecomputedInfo<'a> {
    pub path: &'a Path,
    pub items: &'a [InfoItem],
    pub slots: &'a [Symbol],
    pub module_name: &'a str,
}

impl TargetSpec {
    /// Parse a CLI target argument: either `<file:line:col>` (1-indexed) or `<Symbol::path>`.
    pub fn parse_cli(raw: &str, in_filter: Option<String>) -> Result<Self, RefactorError> {
        if let Some((path, line, col)) = try_parse_location(raw) {
            return Ok(TargetSpec::Location { path, line, col });
        }
        if raw.trim().is_empty() {
            return Err(RefactorError::InvalidTarget("empty target specification".into()));
        }
        Ok(TargetSpec::SymbolPath {
            path: raw.to_owned(),
            in_filter,
        })
    }
}

fn try_parse_location(raw: &str) -> Option<(PathBuf, usize, usize)> {
    let mut parts = raw.rsplitn(3, ':');
    let col_s = parts.next()?;
    let line_s = parts.next()?;
    let path_s = parts.next()?;
    if path_s.is_empty() || path_s.ends_with(':') {
        return None;
    }
    let line = line_s.parse::<usize>().ok()?;
    let col = col_s.parse::<usize>().ok()?;
    Some((PathBuf::from(path_s), line, col))
}

/// Resolve a [`TargetSpec`] against `snapshot`, returning the resolved target
/// and any warnings produced under `allow_errors`.
pub fn resolve_target(
    snapshot: &mut WorkspaceSnapshot,
    spec: &TargetSpec,
    allow_errors: bool,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<(ResolvedTarget, Vec<String>), RefactorError> {
    match spec {
        TargetSpec::Location { path, line, col } => {
            let canon = snapshot.ensure_file(path)?;
            let text = snapshot
                .file_text(&canon)
                .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", path.display())))?;
            let offset = line_col_to_byte(text, *line, *col)?;
            resolve_at_offset(snapshot, &canon, offset, allow_errors, precomputed)
        }
        TargetSpec::ByteOffset { path, offset } => {
            let canon = snapshot.ensure_file(path)?;
            resolve_at_offset(snapshot, &canon, *offset, allow_errors, precomputed)
        }
        TargetSpec::SymbolPath { path, in_filter } => {
            let target = resolve_symbol_path(snapshot, path, in_filter.as_deref())?;
            Ok((target, Vec::new()))
        }
    }
}

/// Determine whether the cursor at `spec` points to a renameable symbol, and if
/// so return the highlight span and initial placeholder text for LSP `prepareRename`.
pub fn prepare_rename(
    snapshot: &mut WorkspaceSnapshot,
    spec: &TargetSpec,
    allow_errors: bool,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<Option<PrepareRename>, RefactorError> {
    let (canon, offset) = match spec {
        TargetSpec::Location { path, line, col } => {
            let canon = snapshot.ensure_file(path)?;
            let text = snapshot
                .file_text(&canon)
                .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", path.display())))?;
            let offset = line_col_to_byte(text, *line, *col)?;
            (canon, offset)
        }
        TargetSpec::ByteOffset { path, offset } => (snapshot.ensure_file(path)?, *offset),
        TargetSpec::SymbolPath { .. } => {
            let (target, _) = resolve_target(snapshot, spec, allow_errors, precomputed)?;
            let (span, placeholder) = match &target {
                ResolvedTarget::Local { def_span, name, .. } => (*def_span, name.clone()),
                ResolvedTarget::Global { name_span, short, .. } => (*name_span, short.clone()),
            };
            return Ok(Some(PrepareRename {
                span,
                placeholder,
                target,
            }));
        }
    };

    let text = snapshot
        .file_text(&canon)
        .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", canon.display())))?
        .to_owned();

    // Refuse rename on import module path itself (not on selective `{ sym }`).
    let entry = snapshot.file(&canon).unwrap().clone();
    for imp in &entry.imports {
        if imp.span.start <= offset && offset <= imp.span.end {
            let in_sel = imp
                .selections
                .iter()
                .find(|(_, full, _)| full.start <= offset && offset <= full.end);
            if in_sel.is_none() {
                return Ok(None);
            }
        }
    }

    let (target, _) = match resolve_at_offset(snapshot, &canon, offset, allow_errors, precomputed) {
        Ok(res) => res,
        Err(RefactorError::NotFound(_)) => return Ok(None),
        Err(e) => return Err(e),
    };

    // Determine exact token span under cursor and placeholder name.
    let (span, placeholder) = match &target {
        ResolvedTarget::Local { name, .. } => {
            let tok = ident_span_at(&text, offset).unwrap_or(Span { start: offset, end: offset });
            (tok, name.clone())
        }
        ResolvedTarget::Global { short, .. } => {
            let tok = ident_span_at(&text, offset).unwrap_or(Span { start: offset, end: offset });
            (tok, short.clone())
        }
    };
    if span.start >= span.end {
        return Ok(None);
    }
    Ok(Some(PrepareRename {
        span,
        placeholder,
        target,
    }))
}

fn resolve_at_offset(
    snapshot: &mut WorkspaceSnapshot,
    canon: &Path,
    offset: u32,
    allow_errors: bool,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<(ResolvedTarget, Vec<String>), RefactorError> {
    let entry = snapshot
        .file(canon)
        .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", canon.display())))?
        .clone();
    let text = entry.text.as_str();
    let ast = parse_file(text);
    let mut warnings = Vec::new();

    // 0. Selective import entry `import m::{ sym };`.
    for imp in &entry.imports {
        if imp.span.start <= offset && offset <= imp.span.end {
            if let Some((sel_name, _, _)) = imp
                .selections
                .iter()
                .find(|(_, full, _)| full.start <= offset && offset <= full.end)
                && let Some(dep_mod) = &imp.resolved_module
                && let Some(target) = find_exported_decl(snapshot, dep_mod, sel_name)
            {
                return Ok((target, warnings));
            }
            return Err(RefactorError::NotFound(
                "cursor is on an import path rather than a renameable symbol".into(),
            ));
        }
    }

    // Gather InfoItems + slots (reusing precomputed info if available for this path).
    let owned_info;
    let (items, slots, mod_name): (&[InfoItem], &[Symbol], &str) =
        if let Some(pre) = precomputed && canonical_or_raw(pre.path) == canon {
            (pre.items, pre.slots, pre.module_name)
        } else {
            owned_info = collect_file_symbols(
                &snapshot.cache,
                canon,
                text,
                &snapshot.roots,
                &snapshot.overlays,
                &Stop::default(),
            );
            if owned_info.has_errors() {
                let first = owned_info
                    .diagnostics
                    .iter()
                    .find(|d| d.severity == heather_k1_modules::editor::Severity::Error)
                    .unwrap();
                let rendered = files::diagnostic(&files::label(canon), text, first.span, &first.message);
                if !allow_errors {
                    return Err(RefactorError::BrokenFile {
                        path: canon.to_path_buf(),
                        message: rendered,
                    });
                }
                warnings.push(format!(
                    "{}: elaboration had errors; falling back to partial/syntactic resolution ({})",
                    files::label(canon),
                    first.message
                ));
            }
            (&owned_info.items, &owned_info.slots, &owned_info.module_name)
        };

    // 1. Exact InfoKind::Member (dot methods, dot fields, struct literal/pattern/corec/designation fields).
    if let Some((id, name, span)) = member_info_at(items, offset) {
        let member_text = text
            .get(span.start as usize..span.end as usize)
            .unwrap_or_default();
        let (sym_mod, sym_name) = resolve_slot_name(id, name, slots, mod_name);
        if let Some(target) = resolve_member_symbol(snapshot, sym_mod, sym_name, member_text) {
            return Ok((target, warnings));
        }
    }

    // Guard: never mis-resolve an unresolved `.member` to a local or global of the same name.
    if dot_member_at(text, offset).is_some() {
        return Err(RefactorError::NotFound(format!(
            "cannot resolve member at {}",
            format_loc(canon, text, offset)
        )));
    }

    // 2. Exact InfoKind::LocalDef / LocalRef.
    if let Some(def_span) = local_def_at(items, offset) {
        let name = text
            .get(def_span.start as usize..def_span.end as usize)
            .ok_or_else(|| RefactorError::NotFound("invalid local span".into()))?
            .to_owned();
        let decl_span = enclosing_scope_span(&ast, def_span);
        return Ok((
            ResolvedTarget::Local {
                path: canon.to_path_buf(),
                decl_span,
                def_span,
                name,
            },
            warnings,
        ));
    }

    // 3. Exact InfoKind::Global (path, constructor, type, owner prefix, register/designation/corec).
    if let Some((id, name, _)) = global_at(items, offset) {
        let (sym_mod, sym_name) = resolve_slot_name(id, name, slots, mod_name);
        if let Some(target) = lookup_global_in_module(snapshot, sym_mod, sym_name) {
            return Ok((target, warnings));
        }
    }

    // 4. Cursor directly on a declaration, constructor, or field name in this file.
    if let Some(decl) = entry
        .decls
        .iter()
        .find(|d| d.name_span.start <= offset && offset <= d.name_span.end)
    {
        return Ok((decl_to_target(&entry, decl), warnings));
    }

    // 5. Cursor on a `namespace Foo` or `fn Foo::m` qualifier prefix in this file.
    if let Some(ident_sp) = ident_span_at(text, offset) {
        let ident = &text[ident_sp];
        // Check if it matches a type in this module when on a `namespace Foo` or `fn Foo::m` header.
        if let Some(decl) = entry
            .decls
            .iter()
            .find(|d| d.kind.is_type() && (d.name == ident || d.qualified == ident))
            && is_type_header_ref(&ast, ident_sp)
        {
            return Ok((decl_to_target(&entry, decl), warnings));
        }
    }

    // 6. Lexical / syntactic fallback (primarily when `allow_errors` or section header).
    if let Some(full) = path_at(text, offset) {
        let ns = enclosing_namespace(&ast, offset).unwrap_or_default();
        if !full.contains("::")
            && let Some((decl_span, def_span)) = find_local_binder(&ast, offset, &full)
            && !is_ctor_in_scope(snapshot, &entry, &ns, &full)
            && full != "Zero"
        {
            return Ok((
                ResolvedTarget::Local {
                    path: canon.to_path_buf(),
                    decl_span,
                    def_span,
                    name: full,
                },
                warnings,
            ));
        }
        if let Some(target) = resolve_in_module_scope(&entry, &ns, &full) {
            return Ok((target, warnings));
        }
        for imp in &entry.imports {
            if let Some(dep_mod) = &imp.resolved_module
                && let Some(target) = find_exported_decl(snapshot, dep_mod, &full)
            {
                return Ok((target, warnings));
            }
        }
    }

    Err(RefactorError::NotFound(format!(
        "no symbol found at {}",
        format_loc(canon, text, offset)
    )))
}

fn resolve_symbol_path(
    snapshot: &mut WorkspaceSnapshot,
    query: &str,
    in_filter: Option<&str>,
) -> Result<ResolvedTarget, RefactorError> {
    // If `query` starts with a module path that hasn't been loaded yet (e.g. a library module
    // `std::data::list::list::List::len`), try locating its file via `snapshot.roots.locate`.
    let parts: Vec<&str> = query.split("::").collect();
    for split in (1..parts.len()).rev() {
        if let Some(located) = snapshot.roots.locate(&parts[..split]) {
            let _ = snapshot.ensure_file(&located);
            break;
        }
    }
    if let Some(filter) = in_filter {
        let p = Path::new(filter);
        if p.is_file() {
            let _ = snapshot.ensure_file(p);
        } else {
            let fparts: Vec<&str> = filter.split("::").collect();
            if let Some(located) = snapshot.roots.locate(&fparts) {
                let _ = snapshot.ensure_file(&located);
            }
        }
    }

    let candidate_modules: Vec<String> = match in_filter {
        Some(filter) => {
            let mods = snapshot.filter_modules(filter);
            if mods.is_empty() {
                return Err(RefactorError::NotFound(format!(
                    "--in `{filter}` matched no module or file in the workspace"
                )));
            }
            mods
        }
        None => {
            // Search workspace modules first; also include loaded library modules when
            // `query` includes a module prefix that matches them.
            let mut mods: Vec<String> = snapshot.workspace_modules().iter().cloned().collect();
            for entry in snapshot.all_files() {
                if entry.in_library && query.starts_with(&format!("{}::", entry.module)) {
                    mods.push(entry.module.clone());
                }
            }
            mods.sort();
            mods.dedup();
            mods
        }
    };

    let mut exact_full: Vec<ResolvedTarget> = Vec::new();
    let mut exact_qual: Vec<ResolvedTarget> = Vec::new();
    let mut exact_bare: Vec<ResolvedTarget> = Vec::new();

    for m in &candidate_modules {
        let Some(entry) = snapshot.module_file(m) else { continue };
        for d in &entry.decls {
            let full_mod_path = format!("{}::{}", entry.module, d.qualified);
            if full_mod_path == query {
                exact_full.push(decl_to_target(entry, d));
            } else if d.qualified == query {
                exact_qual.push(decl_to_target(entry, d));
            } else if d.kind == DeclKind::Constructor
                && d.bare_ctor
                && format!("{}{}", d.ns_prefix, d.name) == query
            {
                exact_bare.push(decl_to_target(entry, d));
            }
        }
    }

    let chosen = if !exact_full.is_empty() {
        exact_full
    } else if !exact_qual.is_empty() {
        exact_qual
    } else {
        exact_bare
    };

    match chosen.len() {
        1 => Ok(chosen.into_iter().next().unwrap()),
        0 => {
            let all_names: Vec<String> = candidate_modules
                .iter()
                .filter_map(|m| snapshot.module_file(m))
                .flat_map(|e| e.decls.iter().map(|d| d.qualified.clone()))
                .collect();
            let hint = files::nearest(query, all_names.iter().map(String::as_str))
                .map(|near| format!("\nDid you mean `{near}`?"))
                .unwrap_or_default();
            Err(RefactorError::NotFound(format!(
                "symbol `{query}` not found{hint}"
            )))
        }
        _ => {
            let mut lines = vec![format!(
                "symbol `{query}` is ambiguous ({} matches); specify a full module path or pass `--in <file-or-module>`:",
                chosen.len()
            )];
            for c in &chosen {
                if let ResolvedTarget::Global { path, module, qualified, name_span, .. } = c {
                    let (line, col) = snapshot
                        .file_text(path)
                        .map_or((1, 1), |t| byte_to_line_col(t, name_span.start));
                    lines.push(format!(
                        "  {module}::{qualified}  ({}:{line}:{col})",
                        files::label(path)
                    ));
                }
            }
            Err(RefactorError::AmbiguousTarget(lines.join("\n")))
        }
    }
}

pub fn resolve_slot_name<'a>(
    id: u32,
    name: &'a str,
    slots: &'a [Symbol],
    current_module: &'a str,
) -> (&'a str, &'a str) {
    if let Some(sym) = slots.get(id as usize) {
        (sym.module.as_str(), sym.name.as_str())
    } else {
        (current_module, name)
    }
}

pub fn lookup_global_in_module(
    snapshot: &WorkspaceSnapshot,
    module: &str,
    name: &str,
) -> Option<ResolvedTarget> {
    let entry = snapshot.module_file(module)?;
    if let Some(d) = find_decl_in_entry(entry, name) {
        return Some(decl_to_target(entry, d));
    }
    // Map synthetic `Owner::mk`, `Owner::rec`, `Owner::corec` back to `Owner`.
    for suffix in ["::mk", "::rec", "::corec"] {
        if let Some(owner) = name.strip_suffix(suffix)
            && let Some(d) = find_decl_in_entry(entry, owner)
        {
            return Some(decl_to_target(entry, d));
        }
    }
    None
}

fn resolve_member_symbol(
    snapshot: &WorkspaceSnapshot,
    module: &str,
    sym_name: &str,
    member_text: &str,
) -> Option<ResolvedTarget> {
    let entry = snapshot.module_file(module)?;
    // Case 1: `sym_name` is the owner type (`Point`) and `member_text` is a field (`x`).
    if let Some(owner) = find_decl_in_entry(entry, sym_name) {
        if owner.kind.is_type() || owner.name != member_text {
            let field_qual = format!("{}::{member_text}", owner.qualified);
            if let Some(field) = find_decl_in_entry(entry, &field_qual) {
                return Some(decl_to_target(entry, field));
            }
        }
        return Some(decl_to_target(entry, owner));
    }
    None
}

pub fn find_decl_in_entry<'a>(entry: &'a FileEntry, name: &str) -> Option<&'a DeclInfo> {
    entry
        .decls
        .iter()
        .find(|d| d.qualified == name)
        .or_else(|| {
            entry.decls.iter().find(|d| {
                d.kind == DeclKind::Constructor
                    && d.bare_ctor
                    && format!("{}{}", d.ns_prefix, d.name) == name
            })
        })
}

fn find_exported_decl(
    snapshot: &WorkspaceSnapshot,
    start_module: &str,
    name: &str,
) -> Option<ResolvedTarget> {
    let mut visited = std::collections::BTreeSet::from([start_module.to_owned()]);
    let mut queue = std::collections::VecDeque::from([start_module.to_owned()]);
    while let Some(cur) = queue.pop_front() {
        let Some(entry) = snapshot.module_file(&cur) else { continue };
        if let Some(d) = find_decl_in_entry(entry, name)
            && !d.private
        {
            return Some(decl_to_target(entry, d));
        }
        let facade = entry.imports.iter().any(|i| i.export);
        for imp in &entry.imports {
            if facade && !imp.export {
                continue;
            }
            if let Some(dep) = &imp.resolved_module
                && visited.insert(dep.clone())
            {
                queue.push_back(dep.clone());
            }
        }
    }
    None
}

pub fn decl_to_target(entry: &FileEntry, d: &DeclInfo) -> ResolvedTarget {
    ResolvedTarget::Global {
        path: entry.path.clone(),
        module: entry.module.clone(),
        qualified: d.qualified.clone(),
        short: d.name.clone(),
        ns_prefix: d.ns_prefix.clone(),
        header_qualifier: d.header_qualifier.clone(),
        owner: d.owner.clone(),
        owner_qualified: d.owner_qualified.clone(),
        kind: d.kind,
        full_span: d.full_span,
        qualified_name_span: d.qualified_name_span,
        name_span: d.name_span,
        private: d.private,
        bare_ctor: d.bare_ctor,
        has_equation: d.has_equation,
        first_explicit_param_type: d.first_explicit_param_type.clone(),
        explicit_param_count: d.explicit_param_count,
    }
}

fn is_type_header_ref(ast: &Ast<'_>, span: Span) -> bool {
    for d in &ast.decls {
        if let Item::Namespace(ns, _) = &d.kind.item
            && ns.span == span
        {
            return true;
        }
    }
    ast.syntax.iter().any(|s| match s {
        Surface::Qualifier(_, parts) => parts.iter().any(|p| p.span == span),
        _ => false,
    })
}

fn format_loc(path: &Path, text: &str, offset: u32) -> String {
    let (line, col) = byte_to_line_col(text, offset);
    format!("{}:{line}:{col}", files::label(path))
}

pub fn ident_span_at(source: &str, pos: u32) -> Option<Span> {
    let idx = (pos as usize).min(source.len());
    let is_ident = |c: char| heather_syntax_v2::in_name(c) || c == '\'';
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
    (start < end).then_some(Span {
        start: start as u32,
        end: end as u32,
    })
}

pub fn path_at(source: &str, pos: u32) -> Option<String> {
    let idx = (pos as usize).min(source.len());
    let is_path = |c: char| heather_syntax_v2::in_name(c) || c == ':' || c == '\'';
    let mut start = idx;
    while start > 0 {
        let prev = source[..start].chars().next_back()?;
        if is_path(prev) {
            start -= prev.len_utf8();
        } else {
            break;
        }
    }
    let mut end = idx;
    while end < source.len() {
        let next = source[end..].chars().next()?;
        if is_path(next) {
            end += next.len_utf8();
        } else {
            break;
        }
    }
    let s = source[start..end].trim_matches(':');
    (!s.is_empty()).then(|| s.to_owned())
}

pub fn dot_member_at(source: &str, pos: u32) -> Option<String> {
    let sp = ident_span_at(source, pos)?;
    let before = source[..sp.start as usize].trim_end();
    if before.ends_with('.') && !before.ends_with("..") {
        Some(source[sp].to_owned())
    } else {
        None
    }
}

fn resolve_in_module_scope(entry: &FileEntry, namespace: &str, name: &str) -> Option<ResolvedTarget> {
    let mut scope = namespace;
    loop {
        let full = format!("{scope}{name}");
        if let Some(d) = find_decl_in_entry(entry, &full) {
            return Some(decl_to_target(entry, d));
        }
        let outer = scope.strip_suffix("::")?;
        scope = &scope[..outer.rfind("::").map_or(0, |i| i + 2)];
    }
}

fn is_ctor_in_scope(
    snapshot: &WorkspaceSnapshot,
    entry: &FileEntry,
    ns: &str,
    name: &str,
) -> bool {
    if let Some(ResolvedTarget::Global { kind: DeclKind::Constructor, .. }) =
        resolve_in_module_scope(entry, ns, name)
    {
        return true;
    }
    for imp in &entry.imports {
        if let Some(dep) = &imp.resolved_module
            && let Some(ResolvedTarget::Global { kind: DeclKind::Constructor, .. }) =
                find_exported_decl(snapshot, dep, name)
        {
            return true;
        }
    }
    false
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

pub fn enclosing_scope_span(ast: &Ast<'_>, def_span: Span) -> Span {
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

/// Lexical local binder lookup (used for `allow_errors` fallback when a declaration
/// fails to elaborate before reaching `pos`).
pub fn find_local_binder(ast: &Ast<'_>, pos: u32, target: &str) -> Option<(Span, Span)> {
    fn section_params<'a>(
        ast: &'a Ast<'_>,
        id: DeclId,
    ) -> &'a [heather_syntax_v2::Node<heather_syntax_v2::Param>] {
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
                    if let Some(s) = sort && ast[*s].span.start <= pos && pos <= ast[*s].span.end {
                        find_in_expr(ast, *s, pos, target, &mut best, decl.span);
                    }
                    for f in fields {
                        if f.span.start <= pos && pos <= f.span.end {
                            find_in_expr(ast, f.kind.value, pos, target, &mut best, decl.span);
                        }
                        if ast[f.kind.name.kind] == target && pos > f.kind.name.span.end {
                            best = Some((decl.span, f.kind.name.span));
                        }
                    }
                    return best;
                }
                Item::Inductive(h, sort, ctors) => {
                    let mut best = inherited;
                    scan_params(ast, &h.params, pos, target, &mut best, decl.span);
                    if let Some(s) = sort && ast[*s].span.start <= pos && pos <= ast[*s].span.end {
                        find_in_expr(ast, *s, pos, target, &mut best, decl.span);
                    }
                    for c in ctors {
                        if c.span.start <= pos && pos <= c.span.end {
                            scan_params(ast, &c.kind.params, pos, target, &mut best, decl.span);
                            if let Some(res) = c.kind.result
                                && ast[res].span.start <= pos
                                && pos <= ast[res].span.end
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

    fn find_in_pat(
        ast: &Ast<'_>,
        pat: PatId,
        target: &str,
        best: &mut Option<(Span, Span)>,
        scope_span: Span,
    ) {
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

    fn find_in_expr(
        ast: &Ast<'_>,
        id: ExprId,
        pos: u32,
        target: &str,
        best: &mut Option<(Span, Span)>,
        scope_span: Span,
    ) {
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
            | Expr::Ranged(e) => find_in_expr(ast, *e, pos, target, best, scope_span),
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
                for branch in [*yes, *no] {
                    if ast[branch].span.start <= pos && pos <= ast[branch].span.end {
                        if let Some(c) = capture && ast[c.kind] == target {
                            *best = Some((scope_span, c.span));
                        }
                        find_in_expr(ast, branch, pos, target, best, scope_span);
                    }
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
                                && ((name.span.start <= pos && pos <= name.span.end)
                                    || pos >= st.span.end)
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
