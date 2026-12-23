//! Declaration-by-declaration checking for an editor buffer.
//!
//! Imports are checked through the module cache (reading unsaved overlays from
//! memory where present), then the open file is elaborated one root at a time,
//! continuing past errors:
//! - A broken theorem is restated as an axiom via `state()` so later users
//!   still check without false errors.
//! - A broken function or nominal declaration records its names so later
//!   declarations that fail while referencing them get a hint naming the broken
//!   declaration instead of a misleading cascade error.
use super::*;
use std::path::PathBuf;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Hint,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub span: s::Span,
    pub severity: Severity,
    pub message: String,
}

#[derive(Clone, Debug, Default)]
pub struct CheckResult {
    pub diagnostics: Vec<Diagnostic>,
    pub checked_decls: usize,
    pub direct_imports: Vec<PathBuf>,
}

/// Reported right before elaborating each declaration root so a supervisor can
/// identify which declaration caused an out-of-memory abort or timeout.
pub struct DeclNotice<'a> {
    pub hash: Hash,
    pub name: &'a str,
    pub span: s::Span,
}

/// Check one open editor buffer against its imports and unsaved overlays.
pub fn check_document(
    cache: &Path,
    path: &Path,
    text: &str,
    roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>,
    skip: &BTreeSet<Hash>,
    on_decl: &mut dyn FnMut(DeclNotice<'_>),
) -> CheckResult {
    let mut diagnostics = Vec::new();
    if text.len() > u32::MAX as usize {
        diagnostics.push(Diagnostic {
            span: s::Span { start: 0, end: 0 },
            severity: Severity::Error,
            message: "source exceeds 32-bit span limit".into(),
        });
        return CheckResult { diagnostics, checked_decls: 0, direct_imports: Vec::new() };
    }

    let discovery = match files::discover_for_editor(path, text, roots, overlays) {
        Ok(d) => d,
        Err(msg) => {
            diagnostics.push(Diagnostic {
                span: s::Span { start: 0, end: 0 },
                severity: Severity::Error,
                message: msg,
            });
            return CheckResult { diagnostics, checked_decls: 0, direct_imports: Vec::new() };
        }
    };

    let direct_import_paths: Vec<PathBuf> = discovery
        .direct_imports
        .iter()
        .filter_map(|(name, _)| discovery.upstream.iter().find(|s| s.name == *name).map(|s| s.path.clone()))
        .collect();

    for (span, message) in &discovery.errors {
        diagnostics.push(Diagnostic { span: *span, severity: Severity::Error, message: message.clone() });
    }

    // Parse the open file with error recovery so surviving declarations still
    // elaborate even when another declaration has a syntax error.
    let full_ast = scoped_ast(text);
    for err in &full_ast.errors {
        diagnostics.push(Diagnostic {
            span: err.span,
            severity: Severity::Error,
            message: err.describe(text),
        });
    }

    // Separate leading imports from declarations and collect import filters.
    let mut import_filters: BTreeMap<(u32, u32), Filter> = BTreeMap::new();
    let mut decl_roots = Vec::new();
    let mut seen_decl = false;
    for &root in &full_ast.roots {
        let (scope, id) = leaf(&full_ast, root);
        let decl = &full_ast[id];
        if let Item::Import(_) = &decl.kind.item {
            if !scope.is_empty() || seen_decl {
                diagnostics.push(Diagnostic {
                    span: decl.span,
                    severity: Severity::Error,
                    message: "imports must come before the first declaration".into(),
                });
            } else {
                let selection = full_ast.selections.iter().find(|(r, _)| *r == id).map(|(_, names)| {
                    names.iter().map(|name| {
                        let prefix = full_ast.syntax.iter().find_map(|item| match item {
                            s::Surface::Qualifier(n, path) if n == name => Some(path.as_slice()),
                            _ => None,
                        }).unwrap_or_default();
                        prefix.iter().chain([name]).map(|n| full_ast[n.kind]).collect::<Vec<_>>().join("::")
                    }).collect()
                });
                import_filters.insert((decl.span.start, decl.span.end), Filter { export: decl.kind.public, selection });
            }
        } else {
            seen_decl = true;
            decl_roots.push(root);
        }
    }

    // Build upstream modules through the segment cache.
    let upstream_build = if discovery.upstream.is_empty() {
        Some(Build::default())
    } else {
        match build_files(cache, &discovery.upstream) {
            Ok(b) => Some(b),
            Err(err) => {
                // Attribute the upstream error to the first direct import span
                // (or start of file if none).
                let span = discovery
                    .direct_imports
                    .first()
                    .map_or(s::Span { start: 0, end: 0 }, |(_, s)| *s);
                diagnostics.push(Diagnostic {
                    span,
                    severity: Severity::Error,
                    message: err.to_string(),
                });
                None
            }
        }
    };

    let Some(upstream_build) = upstream_build else {
        return CheckResult { diagnostics, checked_decls: 0, direct_imports: direct_import_paths };
    };

    // Prepare upstream import plan, registry view, and visibility scope.
    let upstream_project: Project<'_> = match discovery
        .upstream
        .iter()
        .map(|src| {
            let mut u = Unit::parse(&src.text)?;
            u.label = files::label(&src.path);
            u.imports.clone_from(&src.imports);
            Ok((src.name.clone(), u))
        })
        .collect::<Result<_>>()
    {
        Ok(p) => p,
        Err(err) => {
            diagnostics.push(Diagnostic {
                span: s::Span { start: 0, end: 0 },
                severity: Severity::Error,
                message: err.to_string(),
            });
            return CheckResult { diagnostics, checked_decls: 0, direct_imports: direct_import_paths };
        }
    };

    let mut seen_mods = BTreeSet::new();
    let mut order = Vec::new();
    let mut valid_imports = Vec::new();
    let mut valid_filters = Vec::new();
    let mut valid_spans = Vec::new();
    for (dep, span) in &discovery.direct_imports {
        let Some(seg) = upstream_build.modules.get(dep.as_str()) else { continue };
        valid_imports.push(dep.clone());
        valid_spans.push(*span);
        valid_filters.push(
            import_filters
                .remove(&(span.start, span.end))
                .unwrap_or(Filter { export: false, selection: None }),
        );
        for module in seg.dependencies.iter().chain([dep]) {
            if seen_mods.insert(module.clone()) {
                order.push(module.clone());
            }
        }
    }

    let (slots, deps) = match import_plan(&order, &upstream_project, &upstream_build.modules) {
        Ok(plan) => plan,
        Err(err) => {
            diagnostics.push(Diagnostic {
                span: s::Span { start: 0, end: 0 },
                severity: Severity::Error,
                message: err.to_string(),
            });
            return CheckResult { diagnostics, checked_decls: 0, direct_imports: direct_import_paths };
        }
    };

    let view = match collect_registry_view(&order, &upstream_build.modules, &slots) {
        Ok(v) => v,
        Err(msg) => {
            let span = valid_spans.first().copied().unwrap_or(s::Span { start: 0, end: 0 });
            diagnostics.push(Diagnostic { span, severity: Severity::Error, message: msg });
            return CheckResult { diagnostics, checked_decls: 0, direct_imports: direct_import_paths };
        }
    };

    // Collect declared names for visibility shadowing and seeding.
    let mut own_names_owned = Vec::new();
    let mut has_derives = false;
    for &root in &decl_roots {
        let (scope, id) = leaf(&full_ast, root);
        if matches!(full_ast[id].kind.item, Item::Axiom(..))
            && matches!(derive_wire::request(&full_ast, id), Ok(Some(_)))
        {
            has_derives = true;
        }
        collect_declared_names(&full_ast, &scope, id, &mut own_names_owned);
    }
    let own_set: HashSet<&str> = own_names_owned.iter().map(String::as_str).collect();
    let mut vis_errors = Vec::new();
    let (scope, _hidden) = visibility_of(
        &valid_imports,
        &valid_filters,
        &valid_spans,
        &own_set,
        &upstream_build.modules,
        &slots,
        &mut vis_errors,
    );
    for (span, message) in vis_errors {
        diagnostics.push(Diagnostic { span, severity: Severity::Error, message });
    }

    let mut decl_ast = scoped_ast(text);
    // Syntax errors have already been reported from `full_ast.errors`; clear
    // them so `Module::extend_in_place` elaborates the surviving roots.
    decl_ast.errors.clear();
    decl_ast.roots = decl_roots.clone();

    let row_name_refs: Vec<&str> = own_names_owned.iter().map(String::as_str).collect();
    let decl_outcome = if !slots.is_empty() && !has_derives {
        match lazy::Index::new(&deps, &slots, scope.as_ref(), &view) {
            Ok(index) => {
                let on_decl_cell = std::cell::RefCell::new(on_decl);
                match index.within_ast(
                    &discovery.module_name,
                    text,
                    &decl_ast,
                    &row_name_refs,
                    None,
                    |_, m, load| {
                        Ok(elaborate_roots(
                            text,
                            &decl_ast,
                            m,
                            load,
                            true,
                            skip,
                            &mut |notice| (on_decl_cell.borrow_mut())(notice),
                        )?)
                    },
                ) {
                    Ok(found) => found.value,
                    Err(err) => {
                        diagnostics.push(Diagnostic {
                            span: s::Span { start: 0, end: 0 },
                            severity: Severity::Error,
                            message: err.to_string(),
                        });
                        (Vec::new(), 0)
                    }
                }
            }
            Err(err) => {
                diagnostics.push(Diagnostic {
                    span: s::Span { start: 0, end: 0 },
                    severity: Severity::Error,
                    message: err.to_string(),
                });
                (Vec::new(), 0)
            }
        }
    } else {
        let implied_tactics = implied(&decl_ast, &deps);
        let live = view.table("tactic").iter().any(|row| {
            row.tactic().is_some_and(|(_, name)| {
                let name = name.rsplit("::").next().unwrap();
                decl_ast.symbols.contains(&name) || implied_tactics.contains(name)
            })
        });
        match with_imports(&discovery.module_name, &deps, &slots, None, live, &view, scope.as_ref()) {
            Ok(mut m) => match elaborate_roots(text, &decl_ast, &mut m, &mut Everything, false, skip, on_decl) {
                Ok(out) => out,
                Err(err) => {
                    diagnostics.push(Diagnostic {
                        span: s::Span { start: 0, end: 0 },
                        severity: Severity::Error,
                        message: err.to_string(),
                    });
                    (Vec::new(), 0)
                }
            },
            Err(err) => {
                diagnostics.push(Diagnostic {
                    span: s::Span { start: 0, end: 0 },
                    severity: Severity::Error,
                    message: err.to_string(),
                });
                (Vec::new(), 0)
            }
        }
    };

    diagnostics.extend(decl_outcome.0);
    diagnostics.sort_by_key(|d| (d.span.start, d.span.end));

    CheckResult {
        diagnostics,
        checked_decls: decl_outcome.1,
        direct_imports: direct_import_paths,
    }
}

fn elaborate_roots(
    source: &str,
    base_ast: &s::Ast<'_>,
    m: &mut Module,
    load: &mut dyn Load,
    on_demand: bool,
    skip: &BTreeSet<Hash>,
    on_decl: &mut dyn FnMut(DeclNotice<'_>),
) -> Result<(Vec<Diagnostic>, usize)> {
    let mut work_ast = base_ast.clone();
    let roots = std::mem::take(&mut work_ast.roots);
    let mut diagnostics = Vec::new();
    let mut broken_names: BTreeSet<String> = BTreeSet::new();
    let mut checked_decls = 0usize;
    let mut has_bool_taut = false;

    for root in roots {
        let (scope, id) = leaf(&work_ast, root);
        let span = work_ast[root].span;
        let name = decl_display_name(&work_ast, &scope, id);
        let hash = root_hash(source, &work_ast, &scope, span);
        if name == "bool_taut" {
            has_bool_taut = true;
        }
        on_decl(DeclNotice { hash, name: &name, span });

        if skip.contains(&hash) {
            diagnostics.push(Diagnostic {
                span,
                severity: Severity::Error,
                message: format!(
                    "checking `{name}` hit the memory or time limit; edit it to try again"
                ),
            });
            recover_failed_root(&mut work_ast, root, &scope, id, m, load, &mut broken_names)?;
            continue;
        }

        work_ast.roots.clear();
        work_ast.roots.push(root);
        let outcome = attempt_elab(m, load, &mut work_ast, false)?;
        match outcome {
            Ok(()) => {
                checked_decls += 1;
            }
            Err(mut err) => {
                // If on-demand skipped mismatch/kernel formatting, retry just
                // this declaration with formatting enabled so the error text
                // matches `heather check` verbatim without loading all imports.
                if on_demand
                    && !err.is_resource_error()
                    && (err.message == "type mismatch" && err.to_string() == "type mismatch"
                        || err.message == "K1 rejected declaration")
                {
                    work_ast.roots.clear();
                    work_ast.roots.push(root);
                    if let Err(formatted) = attempt_elab(m, load, &mut work_ast, true)? {
                        err = formatted;
                    }
                }
                let err_span = if err.span.end == 0 { span } else { err.span };
                let err_msg = err.to_string();
                if let Some(broken) = mentions_broken(source, &work_ast, span, err_span, &err_msg, &broken_names) {
                    diagnostics.push(Diagnostic {
                        span: err_span,
                        severity: Severity::Hint,
                        message: format!("depends on broken declaration `{broken}`"),
                    });
                } else {
                    diagnostics.push(Diagnostic {
                        span: err_span,
                        severity: Severity::Error,
                        message: err_msg,
                    });
                }
                recover_failed_root(&mut work_ast, root, &scope, id, m, load, &mut broken_names)?;
            }
        }
    }

    if has_bool_taut {
        let _ = attempt(m, load, |m| m.register_bool_taut().map_err(invalid));
    }

    Ok((diagnostics, checked_decls))
}

/// Run one declaration root, retrying if `load.supply` fills a vacant import.
/// Propagates `Err(io::Error)` only on a restart ("begin again"), and returns
/// `Ok(Err(elab::Error))` on an elaboration error.
fn attempt_elab(
    m: &mut Module,
    load: &mut dyn Load,
    ast: &mut s::Ast<'_>,
    format_on_demand: bool,
) -> Result<std::result::Result<(), heather_elab_v2_arena::Error>> {
    let (start, reads) = (m.len(), m.registry_reads());
    m.set_format_on_demand(format_on_demand);
    loop {
        let result = m.extend_in_place(ast, false, |_| {});
        let supplied = load.supply(m, m.len() != start);
        match supplied {
            Ok(true) => {
                m.restore_reads(reads.clone());
                continue;
            }
            Ok(false) => {
                m.set_format_on_demand(false);
                return Ok(result);
            }
            Err(restart) => {
                m.set_format_on_demand(false);
                return Err(restart);
            }
        }
    }
}

/// Recover after a declaration fails:
/// - For a `theorem`, restate it as an axiom (`state()`) so later declarations
///   can still use it without false errors.
/// - For anything else (or a theorem whose statement itself fails), record its
///   declared names in `broken_names`.
fn recover_failed_root(
    work_ast: &mut s::Ast<'_>,
    root: s::DeclId,
    scope: &str,
    id: s::DeclId,
    m: &mut Module,
    load: &mut dyn Load,
    broken_names: &mut BTreeSet<String>,
) -> Result<()> {
    if matches!(work_ast[id].kind.item, Item::Theorem(..)) {
        state(work_ast, id, None);
        work_ast.roots.clear();
        work_ast.roots.push(root);
        if attempt_elab(m, load, work_ast, false)?.is_ok() {
            return Ok(());
        }
    }
    let mut names = Vec::new();
    collect_declared_names(work_ast, scope, id, &mut names);
    for full in names {
        if let Some(short) = full.rsplit("::").next() {
            broken_names.insert(short.to_owned());
        }
        broken_names.insert(full);
    }
    Ok(())
}

/// Check if a failed root references any earlier broken declaration name.
fn mentions_broken<'a>(
    source: &str,
    ast: &s::Ast<'_>,
    decl_span: s::Span,
    err_span: s::Span,
    err_msg: &str,
    broken: &'a BTreeSet<String>,
) -> Option<&'a str> {
    if broken.is_empty() {
        return None;
    }
    // Prefer a broken name directly at the error span or named in the error.
    let err_start = ast.tokens.partition_point(|t| t.span.start < err_span.start);
    let err_end = ast.tokens.partition_point(|t| t.span.start < err_span.end);
    for t in &ast.tokens[err_start..err_end] {
        let tok = &source[t.span];
        if let Some(found) = broken.get(tok) {
            return Some(found.as_str());
        }
    }
    for name in broken {
        if err_msg.contains(&format!("`{name}`")) {
            return Some(name.as_str());
        }
    }
    // Fall back to any broken name referenced inside this declaration's tokens.
    let start = ast.tokens.partition_point(|t| t.span.start < decl_span.start);
    let end = ast.tokens.partition_point(|t| t.span.start < decl_span.end);
    for t in &ast.tokens[start..end] {
        let tok = &source[t.span];
        if let Some(found) = broken.get(tok) {
            return Some(found.as_str());
        }
    }
    None
}

fn root_hash(source: &str, ast: &s::Ast<'_>, scope: &str, span: s::Span) -> Hash {
    let start = ast.tokens.partition_point(|t| t.span.start < span.start);
    let end = ast.tokens.partition_point(|t| t.span.start < span.end);
    let mut bytes = Vec::new();
    field(&mut bytes, scope.as_bytes());
    bytes.extend(token_bytes(source, &ast.tokens[start..end]));
    digest(&bytes)
}

fn decl_display_name(ast: &s::Ast<'_>, scope: &str, id: s::DeclId) -> String {
    match &ast[id].kind.item {
        Item::Fn(h, ..)
        | Item::Theorem(h, ..)
        | Item::Axiom(h, ..)
        | Item::Inductive(h, ..)
        | Item::Struct(h, ..)
        | Item::Coinductive(h, ..) => format!("{scope}{}", ast[h.name.kind]),
        Item::Mutual(ids) => ids
            .first()
            .map(|&first| decl_display_name(ast, scope, first))
            .unwrap_or_else(|| "mutual".into()),
        Item::Register(table, _) => format!("register {}", ast[table.kind]),
        Item::LinkedDesignation(op, _) => format!("designation {}", ast[op.kind]),
        _ => "declaration".into(),
    }
}

fn collect_declared_names(ast: &s::Ast<'_>, scope: &str, id: s::DeclId, out: &mut Vec<String>) {
    match &ast[id].kind.item {
        Item::Fn(h, ..) | Item::Theorem(h, ..) | Item::Axiom(h, ..) => {
            let name = ast[h.name.kind];
            if !(ast[id].kind.instance && name == "instance") {
                out.push(format!("{scope}{name}"));
            }
        }
        Item::Inductive(..) | Item::Struct(..) | Item::Coinductive(..) | Item::Mutual(_) => {
            if let Ok((_, names)) = nominal::names(ast, id) {
                for name in names {
                    out.push(format!("{scope}{name}"));
                }
            }
        }
        _ => {}
    }
}

fn collect_registry_view(
    order: &[String],
    done: &impl Finished,
    slots: &[Symbol],
) -> std::result::Result<RegistryView, String> {
    let mut deltas = Vec::new();
    let mut ids = HashMap::default();
    for name in order {
        let seg = &done[name.as_str()];
        if seg.registry_delta.is_empty() {
            continue;
        }
        if ids.is_empty() {
            ids.extend(slots.iter().enumerate().map(|(i, sym)| (sym, i as u32)));
        }
        let relocate = |id| {
            let sym = seg.symbol(id).ok_or_else(|| "registry slot".to_owned())?;
            ids.get(sym).copied().ok_or_else(|| "registry import".to_owned())
        };
        let mut delta = seg.registry_delta.clone();
        for row in &mut delta.entries {
            row.decl_id = relocate(row.decl_id)?;
        }
        for row in &mut delta.instances {
            row.decl_id = relocate(row.decl_id)?;
        }
        deltas.push(delta);
    }
    let view = RegistryView::merge(&deltas.iter().collect::<Vec<_>>());
    for rows in view.all_designations().values() {
        if let [a, b, ..] = rows.as_slice() && !Module::declares(a) {
            return Err(format!(
                "imported modules give `{}` two meanings, `{}` and `{}`",
                a.op, a.method_sym, b.method_sym
            ));
        }
    }
    Ok(view)
}
