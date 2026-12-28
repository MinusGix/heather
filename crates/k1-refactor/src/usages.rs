//! Exact workspace `find_usages` using reverse transitive importer pruning,
//! cached `Segment.slots` / `Body.constants` pruning, and per-file elaboration
//! with `record_info = true` (dropping arenas per file).
use crate::resolve::{PrecomputedInfo, dot_member_at, find_local_binder, path_at, resolve_slot_name};
use crate::workspace::{FileEntry, WorkspaceSnapshot, canonical_or_raw, qualifier_of};
use crate::{DeclKind, RefactorError, ResolvedTarget, Usage, UsageKind, UsageReport};
use heather_elab_v2_arena::{InfoItem, InfoKind, local_occurrences};
use heather_k1_modules::editor::{
    FileInfo, Severity, Stop, collect_file_info, collect_file_info_in_opened, collect_file_symbols,
};
use heather_k1_modules::{Opened, failures, files, open_files};
use heather_syntax_v2::{Ast, DeclId, Expr, Item, Kind, Pattern, Span, Surface, in_name, lex, parse_file};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::{panic, thread};

/// Per-file collected elaboration result (shared across targets in batch mode
/// so each candidate file is elaborated at most once).
pub struct ElaboratedFile {
    pub path: PathBuf,
    pub module: String,
    pub info: FileInfo,
    pub had_errors: bool,
}

/// Find all exact usages of an already-resolved target.
pub fn find_usages_resolved(
    snapshot: &WorkspaceSnapshot,
    target: &ResolvedTarget,
    include_declaration: bool,
    allow_errors: bool,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<UsageReport, RefactorError> {
    match target {
        ResolvedTarget::Local { path, decl_span, def_span, name } => {
            find_local_usages(snapshot, path, *decl_span, *def_span, name, include_declaration, allow_errors, precomputed)
        }
        ResolvedTarget::Global { .. } => {
            let targets = std::slice::from_ref(target);
            let (elab_files, warnings) = elaborate_candidates(snapshot, targets, allow_errors)?;
            let mut usages = Vec::new();
            for ef in &elab_files {
                let Some(entry) = snapshot.file(&ef.path) else { continue };
                collect_global_usages_in_file(
                    snapshot,
                    entry,
                    &ef.info,
                    ef.had_errors,
                    target,
                    include_declaration,
                    &mut usages,
                );
            }
            sort_and_dedup_usages(&mut usages);
            Ok(UsageReport {
                target: Some(target.clone()),
                usages,
                warnings,
            })
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn find_local_usages(
    snapshot: &WorkspaceSnapshot,
    path: &std::path::Path,
    decl_span: Span,
    def_span: Span,
    name: &str,
    include_declaration: bool,
    allow_errors: bool,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<UsageReport, RefactorError> {
    let entry = snapshot
        .file(path)
        .ok_or_else(|| RefactorError::NotFound(format!("{}: file not found", path.display())))?;
    let text = entry.text.as_str();
    let ast = parse_file(text);
    let mut warnings = Vec::new();

    let is_section_param = ast.syntax.iter().any(|s| match s {
        Surface::Section(_, params) => params.iter().any(|p| p.kind.name.span == def_span),
        _ => false,
    });

    // For section params we need info from ALL declarations in the section, so
    // run `collect_file_info` rather than single-decl `precomputed`.
    let owned_info;
    let (items, had_errors): (&[InfoItem], bool) = if !is_section_param
        && let Some(pre) = precomputed
        && canonical_or_raw(pre.path) == entry.path
    {
        (pre.items, false)
    } else {
        owned_info = collect_file_symbols(
            &snapshot.cache,
            &entry.path,
            text,
            &snapshot.roots,
            &snapshot.overlays,
            &Stop::default(),
        );
        let err = owned_info.has_errors();
        if err {
            let first = owned_info
                .diagnostics
                .iter()
                .find(|d| d.severity == Severity::Error)
                .unwrap();
            let rendered = files::diagnostic(&files::label(&entry.path), text, first.span, &first.message);
            if !allow_errors {
                return Err(RefactorError::BrokenFile {
                    path: entry.path.clone(),
                    message: rendered,
                });
            }
            warnings.push(format!(
                "{}: elaboration had errors; supplementing local usages with lexical fallback ({})",
                files::label(&entry.path),
                first.message
            ));
        }
        (&owned_info.items, err)
    };

    let mut spans = local_occurrences(items, def_span, include_declaration);
    if spans.is_empty() || had_errors {
        // Lexical fallback within `decl_span` (also covers broken declarations
        // when `allow_errors` is enabled).
        for tok in &ast.tokens {
            if tok.span.start < decl_span.start || tok.span.end > decl_span.end {
                continue;
            }
            if tok.kind != Kind::Ident || &text[tok.span] != name {
                continue;
            }
            if !include_declaration && tok.span == def_span {
                continue;
            }
            if dot_member_at(text, tok.span.start).is_some() {
                continue;
            }
            if tok.span == def_span
                || find_local_binder(&ast, tok.span.start, name)
                    .is_some_and(|(_, d)| d == def_span)
            {
                spans.push(tok.span);
            }
        }
    }
    spans.sort_by_key(|sp| (sp.start, sp.end));
    spans.dedup();

    let usages = spans
        .into_iter()
        .map(|sp| Usage {
            path: entry.path.clone(),
            span: sp,
            full_span: sp,
            kind: if sp == def_span {
                UsageKind::Declaration
            } else {
                UsageKind::Reference
            },
        })
        .collect();

    Ok(UsageReport {
        target: Some(ResolvedTarget::Local {
            path: entry.path.clone(),
            decl_span,
            def_span,
            name: name.to_owned(),
        }),
        usages,
        warnings,
    })
}

/// Candidate-pruning + per-file `collect_file_info` driver shared by
/// `find_usages` and `plan_batch_rename`.
pub fn elaborate_candidates(
    snapshot: &WorkspaceSnapshot,
    targets: &[ResolvedTarget],
    allow_errors: bool,
) -> Result<(Vec<ElaboratedFile>, Vec<String>), RefactorError> {
    let extra = BTreeSet::new();
    let mut cache = HashMap::new();
    elaborate_candidates_with_extra(snapshot, targets, &extra, allow_errors, false, false, &mut cache)
}

/// Like [`elaborate_candidates`], plus:
/// - `extra_modules` are always retained past Tier-0/Tier-1 pruning (used for
///   cross-file collision/shadowing candidates identified via `ScopeView`),
/// - `include_comments` keeps files that only mention a target in comments,
/// - `need_types` requests full `InfoKind::Inferred` type strings (used for
///   `--to-method`), whereas `false` records symbols only for speed, and
/// - `file_info_cache` reuses any `FileInfo` already computed earlier in the
///   same batch rename to avoid redundant `collect_file_info` passes.
pub fn elaborate_candidates_with_extra(
    snapshot: &WorkspaceSnapshot,
    targets: &[ResolvedTarget],
    extra_modules: &BTreeSet<String>,
    allow_errors: bool,
    include_comments: bool,
    need_types: bool,
    file_info_cache: &mut HashMap<PathBuf, FileInfo>,
) -> Result<(Vec<ElaboratedFile>, Vec<String>), RefactorError> {
    let mut def_modules: BTreeSet<String> = BTreeSet::new();
    let mut candidate_modules: BTreeSet<String> = BTreeSet::new();
    for t in targets {
        let ResolvedTarget::Global { module, private, .. } = t else { continue };
        def_modules.insert(module.clone());
        candidate_modules.insert(module.clone());
        if !private {
            candidate_modules.extend(snapshot.importers_of(module, false));
        }
    }
    candidate_modules.extend(extra_modules.iter().cloned());

    if candidate_modules.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }

    // Tier 0: Whole-word lexical pre-filter before `build_files`. Any non-defining file
    // whose code does not contain any target's leaf identifier (or `_eq` equation lemma)
    // cannot reference it, avoiding elaborating hundreds of unrelated importers.
    // Modules in `extra_modules` were already pre-filtered by `ScopeView` + new leaf name.
    let mut target_needles: Vec<String> = Vec::new();
    for t in targets {
        let ResolvedTarget::Global { short, has_equation, .. } = t else { continue };
        target_needles.push(short.clone());
        if *has_equation {
            target_needles.push(format!("{short}_eq"));
        }
    }
    candidate_modules.retain(|m| {
        def_modules.contains(m)
            || extra_modules.contains(m)
            || snapshot
                .module_file(m)
                .is_some_and(|e| contains_any_ident(&e.text, &target_needles, include_comments))
    });

    let mut warnings = Vec::new();

    // Pre-check candidate parse & import errors cleanly before calling `build_files`.
    for m in &candidate_modules {
        let Some(entry) = snapshot.module_file(m) else { continue };
        if let Some((span, msg)) = entry.import_errors.first().or_else(|| entry.parse_errors.first()) {
            let rendered = files::diagnostic(&files::label(&entry.path), &entry.text, *span, msg);
            if !allow_errors {
                return Err(RefactorError::BrokenFile {
                    path: entry.path.clone(),
                    message: rendered,
                });
            }
            warnings.push(format!(
                "{}: parse/import error ({msg}); falling back to syntactic resolution",
                files::label(&entry.path)
            ));
        }
    }

    // Tier 1: Open/load cached `Segment`s and parsed `Project` ONCE for candidate
    // modules + transitive deps, both for `Segment.slots` / `Body.constants`
    // pruning and so Tier-2 workers share the loaded segments/units without
    // rediscovering or reparsing upstream dependencies per file.
    let cand_vec: Vec<String> = candidate_modules.iter().cloned().collect();
    let cand_sources = snapshot.sources_for(&cand_vec);
    let opened: Option<Opened<'_>> = match &cand_sources {
        Ok(sources) => match open_files(&snapshot.cache, sources) {
            Ok(opened) => Some(opened),
            Err(io_err) => {
                let msg = match failures(io_err) {
                    Ok(f) => f.report(),
                    Err(e) => e,
                };
                if !allow_errors {
                    return Err(RefactorError::BrokenFile {
                        path: snapshot
                            .module_path(&cand_vec[0])
                            .cloned()
                            .unwrap_or_default(),
                        message: msg,
                    });
                }
                warnings.push(format!(
                    "workspace check reported errors; continuing with --allow-errors ({})",
                    msg.lines().next().unwrap_or(&msg)
                ));
                None
            }
        },
        Err(e) => {
            if !allow_errors {
                return Err(e.clone());
            }
            warnings.push(format!("workspace discovery warning: {e}"));
            None
        }
    };

    // Build target symbol sets for `Segment.slots` / `Body.constants` pruning.
    let target_syms = target_symbol_keys(snapshot, targets);

    let mut surviving: Vec<String> = Vec::new();
    for m in &candidate_modules {
        if def_modules.contains(m) || extra_modules.contains(m) {
            surviving.push(m.clone());
            continue;
        }
        let Some(entry) = snapshot.module_file(m) else { continue };
        let keep = match opened.as_ref().and_then(|o| o.modules.get(m.as_str())) {
            Some(seg) => {
                segment_mentions_any(seg, &target_syms)
                    || entry_selects_any(snapshot, entry, targets)
            }
            None => true,
        };
        if keep {
            surviving.push(m.clone());
        }
    }

    // Tier 2: Elaborate each surviving candidate with `record_info = true`,
    // dropping the solver arena after every file to stay light on RAM.
    // Bounded parallelism (up to 8 workers on large stacks) sharing `opened`
    // keeps wide cross-library renames fast and deterministic.
    let work_items: Vec<(String, &FileEntry)> = surviving
        .into_iter()
        .filter_map(|m| snapshot.module_file(&m).map(|e| (m, e)))
        .collect();
    let mut results: Vec<Option<FileInfo>> = Vec::with_capacity(work_items.len());
    let mut pending: Vec<usize> = Vec::new();
    for (idx, (_, entry)) in work_items.iter().enumerate() {
        if let Some(cached) = file_info_cache.remove(&entry.path) {
            results.push(Some(cached));
        } else {
            results.push(None);
            pending.push(idx);
        }
    }

    let workers = thread::available_parallelism()
        .map_or(1, usize::from)
        .clamp(1, 8)
        .min(pending.len());
    if workers > 0 {
        let next = AtomicUsize::new(0);
        let aborted = AtomicBool::new(false);
        let run_worker = || {
            let mut local = Vec::new();
            loop {
                if !allow_errors && aborted.load(Ordering::Relaxed) {
                    break;
                }
                let pos = next.fetch_add(1, Ordering::Relaxed);
                let Some(&idx) = pending.get(pos) else { break };
                let (module, entry) = &work_items[idx];
                let symbols_only = !need_types;
                let info = opened
                    .as_ref()
                    .and_then(|o| collect_file_info_in_opened(o, module, symbols_only, &Stop::default()))
                    .unwrap_or_else(|| {
                        if symbols_only {
                            collect_file_symbols(
                                &snapshot.cache,
                                &entry.path,
                                &entry.text,
                                &snapshot.roots,
                                &snapshot.overlays,
                                &Stop::default(),
                            )
                        } else {
                            collect_file_info(
                                &snapshot.cache,
                                &entry.path,
                                &entry.text,
                                &snapshot.roots,
                                &snapshot.overlays,
                                &Stop::default(),
                            )
                        }
                    });
                if !allow_errors && info.has_errors() {
                    aborted.store(true, Ordering::Relaxed);
                    local.push((idx, info));
                    break;
                }
                local.push((idx, info));
            }
            local
        };
        let batches: Vec<(usize, FileInfo)> = if workers == 1 {
            run_worker()
        } else {
            thread::scope(|scope| {
                let handles: Vec<_> = (1..workers)
                    .map(|_| heather_k1::nesting::spawn(scope, run_worker))
                    .collect();
                let mine = run_worker();
                handles
                    .into_iter()
                    .flat_map(|h| h.join().unwrap_or_else(|e| panic::resume_unwind(e)))
                    .chain(mine)
                    .collect()
            })
        };
        for (idx, info) in batches {
            results[idx] = Some(info);
        }
    }

    if !allow_errors {
        for ((_, entry), info) in work_items.iter().zip(&results) {
            if let Some(info) = info
                && info.has_errors()
            {
                let first = info
                    .diagnostics
                    .iter()
                    .find(|d| d.severity == Severity::Error)
                    .unwrap();
                let rendered =
                    files::diagnostic(&files::label(&entry.path), &entry.text, first.span, &first.message);
                return Err(RefactorError::BrokenFile {
                    path: entry.path.clone(),
                    message: rendered,
                });
            }
        }
    }

    let mut elaborated = Vec::with_capacity(work_items.len());
    for ((m, entry), info) in work_items.into_iter().zip(results) {
        let info = info.expect("every surviving candidate was elaborated");
        let had_errors = info.has_errors();
        if had_errors {
            let first = info
                .diagnostics
                .iter()
                .find(|d| d.severity == Severity::Error)
                .unwrap();
            warnings.push(format!(
                "{}: elaboration failed ({}); using syntactic/module-graph fallback",
                files::label(&entry.path),
                first.message
            ));
        }
        elaborated.push(ElaboratedFile {
            path: entry.path.clone(),
            module: m,
            info,
            had_errors,
        });
    }

    Ok((elaborated, warnings))
}

/// Whole-word identifier pre-filter for Tier 0. When `include_comments` is
/// false, lexes the source (only after a fast substring pre-check) so matches
/// inside `//` comments, string literals, or larger identifiers (e.g. `leb` in
/// `le_of_leb`) do not trigger full file elaboration.
fn contains_any_ident(text: &str, needles: &[String], include_comments: bool) -> bool {
    if !needles.iter().any(|n| text.contains(n.as_str())) {
        return false;
    }
    if include_comments {
        return needles.iter().any(|n| contains_word(text, n));
    }
    lex(text)
        .iter()
        .any(|tok| tok.kind == Kind::Ident && needles.iter().any(|n| &text[tok.span] == n.as_str()))
}

fn contains_word(text: &str, needle: &str) -> bool {
    if needle.is_empty() {
        return false;
    }
    let mut start = 0;
    while let Some(rel) = text[start..].find(needle) {
        let pos = start + rel;
        let end = pos + needle.len();
        let left_ok = text[..pos].chars().next_back().is_none_or(|c| !in_name(c));
        let right_ok = text[end..].chars().next().is_none_or(|c| !in_name(c));
        if left_ok && right_ok {
            return true;
        }
        start = pos + text[pos..].chars().next().map_or(1, char::len_utf8);
    }
    false
}

fn target_symbol_keys(
    snapshot: &WorkspaceSnapshot,
    targets: &[ResolvedTarget],
) -> BTreeSet<(String, String)> {
    let mut keys = BTreeSet::new();
    for t in targets {
        let ResolvedTarget::Global {
            module,
            qualified,
            short,
            ns_prefix,
            owner_qualified,
            kind,
            bare_ctor,
            has_equation,
            ..
        } = t
        else {
            continue;
        };
        keys.insert((module.clone(), qualified.clone()));
        if *has_equation {
            keys.insert((module.clone(), format!("{qualified}_eq")));
        }
        if *kind == DeclKind::Constructor && *bare_ctor {
            keys.insert((module.clone(), format!("{ns_prefix}{short}")));
        }
        if *kind == DeclKind::Field
            && let Some(owner) = owner_qualified
        {
            keys.insert((module.clone(), owner.clone()));
        }
        if kind.is_type() {
            keys.insert((module.clone(), format!("{qualified}::mk")));
            keys.insert((module.clone(), format!("{qualified}::rec")));
            keys.insert((module.clone(), format!("{qualified}::corec")));
            if let Some(entry) = snapshot.module_file(module) {
                let prefix = format!("{qualified}::");
                for d in &entry.decls {
                    if d.qualified.starts_with(&prefix) {
                        keys.insert((module.clone(), d.qualified.clone()));
                        if d.kind == DeclKind::Constructor && d.bare_ctor {
                            keys.insert((module.clone(), format!("{}{}", d.ns_prefix, d.name)));
                        }
                    }
                }
            }
        }
    }
    keys
}

fn segment_mentions_any(
    seg: &heather_k1_modules::Segment,
    keys: &BTreeSet<(String, String)>,
) -> bool {
    let loaded = seg.loaded_symbols();
    let has_slot = loaded
        .iter()
        .any(|s| keys.contains(&(s.module.to_owned(), s.name.to_owned())));
    if !has_slot {
        return false;
    }
    // Refine with `Body.constants` across local declarations if signatures/bodies
    // are decodable; conservatively return `true` if any row cannot be inspected
    // or mentions any target symbol (or if registry deltas mention a target).
    let decl_count = seg.declarations().len();
    for row in 0..decl_count {
        for body in [false, true] {
            match seg.row_constants(row, body) {
                Ok(consts) => {
                    if consts
                        .iter()
                        .any(|s| keys.contains(&(s.module.to_owned(), s.name.to_owned())))
                    {
                        return true;
                    }
                }
                Err(_) => {
                    // Axioms / opaque / nominal rows without body bytes: keep if slot was loaded.
                    if !body {
                        return true;
                    }
                }
            }
        }
    }
    // Check registry delta entries (e.g. `register`, `designation`, instances).
    for row in &seg.registry_delta.entries {
        if let Some(sym) = seg.symbol(row.decl_id)
            && keys.contains(&(sym.module.to_owned(), sym.name.to_owned()))
        {
            return true;
        }
    }
    for row in &seg.registry_delta.designations {
        if keys.iter().any(|(_, n)| *n == row.class_sym || *n == format!("{}::{}", row.class_sym, row.method_sym)) {
            return true;
        }
    }
    false
}

fn entry_selects_any(
    snapshot: &WorkspaceSnapshot,
    entry: &FileEntry,
    targets: &[ResolvedTarget],
) -> bool {
    for imp in &entry.imports {
        let Some(dep) = &imp.resolved_module else { continue };
        for (sel, _, _) in &imp.selections {
            for t in targets {
                let ResolvedTarget::Global {
                    module,
                    qualified,
                    short,
                    ns_prefix,
                    kind,
                    bare_ctor,
                    ..
                } = t
                else {
                    continue;
                };
                if !snapshot.reaches_via_export(dep, module) {
                    continue;
                }
                if sel == qualified
                    || (*kind == DeclKind::Constructor
                        && *bare_ctor
                        && *sel == format!("{ns_prefix}{short}"))
                    || (kind.is_type()
                        && sel
                            .strip_prefix(qualified.as_str())
                            .is_some_and(|r| r.starts_with("::")))
                {
                    return true;
                }
            }
        }
    }
    false
}

/// Collect all exact usages of `target` in `entry` from its `FileInfo` (plus
/// declaration headers, selective imports, type qualifiers, and optional fallback).
pub fn collect_global_usages_in_file(
    snapshot: &WorkspaceSnapshot,
    entry: &FileEntry,
    info: &FileInfo,
    had_errors: bool,
    target: &ResolvedTarget,
    include_declaration: bool,
    out: &mut Vec<Usage>,
) {
    let ast = parse_file(entry.text.as_str());
    let (lit_field_spans, pat_field_spans) = collect_field_site_spans(&ast);
    collect_global_usages_in_file_with_ast(
        snapshot,
        entry,
        &ast,
        &lit_field_spans,
        &pat_field_spans,
        info,
        had_errors,
        target,
        include_declaration,
        out,
    );
}

/// Like [`collect_global_usages_in_file`], reusing a pre-parsed `ast` and
/// precomputed struct-field spans across all targets in a batch rename.
#[allow(clippy::too_many_arguments)]
pub fn collect_global_usages_in_file_with_ast(
    snapshot: &WorkspaceSnapshot,
    entry: &FileEntry,
    ast: &Ast<'_>,
    lit_field_spans: &BTreeSet<u32>,
    pat_field_spans: &BTreeSet<u32>,
    info: &FileInfo,
    had_errors: bool,
    target: &ResolvedTarget,
    include_declaration: bool,
    out: &mut Vec<Usage>,
) {
    let ResolvedTarget::Global {
        path: def_path,
        module: def_module,
        qualified,
        short,
        ns_prefix,
        owner_qualified,
        kind,
        name_span,
        bare_ctor,
        ..
    } = target
    else {
        return;
    };

    let text = entry.text.as_str();
    let is_def_file = entry.path == *def_path;
    let bare_name = format!("{ns_prefix}{short}");

    // 1. Declaration header itself.
    if is_def_file && include_declaration {
        out.push(Usage {
            path: entry.path.clone(),
            span: *name_span,
            full_span: *name_span,
            kind: UsageKind::Declaration,
        });
    }

    // 2. For Type targets, collect `namespace Foo` headers and `fn Foo::*` qualifiers in def_module.
    if is_def_file && kind.is_type() {
        collect_type_header_usages(ast, &ast.roots, "", qualified, &entry.path, out);
    }

    // 2b. Collect recursive self-calls inside the target's own body (structural
    //     and measured recursive calls are lowered before the function's global slot exists).
    if is_def_file
        && matches!(kind, DeclKind::Fn | DeclKind::Method | DeclKind::Theorem)
        && let ResolvedTarget::Global { full_span: decl_span, .. } = target
    {
        collect_recursive_self_calls(ast, *decl_span, *name_span, qualified, short, &entry.path, out);
    }

    // 3. Selective import items `import m::{ ... }`.
    for imp in &entry.imports {
        let Some(dep) = &imp.resolved_module else { continue };
        if !snapshot.reaches_via_export(dep, def_module) {
            continue;
        }
        for (sel_full, full_span, leaf_span) in &imp.selections {
            if sel_full == qualified
                || (*kind == DeclKind::Constructor && *bare_ctor && *sel_full == bare_name)
            {
                out.push(Usage {
                    path: entry.path.clone(),
                    span: *leaf_span,
                    full_span: *full_span,
                    kind: UsageKind::ImportSelection,
                });
            } else if kind.is_type()
                && sel_full
                    .strip_prefix(qualified.as_str())
                    .is_some_and(|r| r.starts_with("::"))
            {
                // `import m::{ Foo::bar };` — prefix `Foo` is a usage of `Foo`.
                let prefix_end = full_span.start + qualified.len() as u32;
                let prefix_span = Span { start: full_span.start, end: prefix_end };
                out.push(Usage {
                    path: entry.path.clone(),
                    span: prefix_span,
                    full_span: prefix_span,
                    kind: UsageKind::ImportSelection,
                });
            }
        }
    }

    // 4. Exact `InfoKind::Global` and `InfoKind::Member` occurrences from elaboration.
    let type_member_prefix = format!("{qualified}::");
    for item in &info.items {
        match item.kind {
            InfoKind::Global(id) => {
                let raw_name = item.ty.as_deref().unwrap_or("");
                let (sym_mod, sym_name) =
                    resolve_slot_name(id, raw_name, &info.slots, &entry.module);
                if sym_mod != def_module {
                    continue;
                }
                let direct_match = sym_name == qualified
                    || (*kind == DeclKind::Constructor && *bare_ctor && sym_name == bare_name);
                if direct_match {
                    let leaf_sp = leaf_segment_span(text, item.span);
                    out.push(Usage {
                        path: entry.path.clone(),
                        span: leaf_sp,
                        full_span: item.span,
                        kind: UsageKind::Reference,
                    });
                } else if kind.is_type() && sym_name.starts_with(&type_member_prefix) {
                    // Handle e.g. `mod::Foo::m`, `Foo::mk`, `Foo::rec`, `Foo::corec`
                    // when `note_path_global`'s owner-prefix lookup didn't cover module-prefixed paths.
                    if let Some(seg_span) = find_type_prefix_segment(text, item.span, qualified, short) {
                        out.push(Usage {
                            path: entry.path.clone(),
                            span: seg_span,
                            full_span: seg_span,
                            kind: UsageKind::QualifierPrefix,
                        });
                    }
                }
            }
            InfoKind::Member(id) => {
                let raw_name = item.ty.as_deref().unwrap_or("");
                let (sym_mod, sym_name) =
                    resolve_slot_name(id, raw_name, &info.slots, &entry.module);
                if sym_mod != def_module {
                    continue;
                }
                if *kind == DeclKind::Field {
                    if owner_qualified.as_deref() == Some(sym_name)
                        && text.get(item.span.start as usize..item.span.end as usize) == Some(short.as_str())
                    {
                        let ukind = if pat_field_spans.contains(&item.span.start) {
                            UsageKind::FieldPattern
                        } else if lit_field_spans.contains(&item.span.start) {
                            UsageKind::FieldInit
                        } else {
                            UsageKind::DotMember
                        };
                        out.push(Usage {
                            path: entry.path.clone(),
                            span: item.span,
                            full_span: item.span,
                            kind: ukind,
                        });
                    }
                } else if !kind.is_type()
                    && (sym_name == qualified
                        || (owner_qualified.as_deref() == Some(sym_name)
                            && text.get(item.span.start as usize..item.span.end as usize)
                                == Some(short.as_str())))
                {
                    out.push(Usage {
                        path: entry.path.clone(),
                        span: item.span,
                        full_span: item.span,
                        kind: UsageKind::DotMember,
                    });
                }
            }
            _ => {}
        }
    }

    // 5. Syntactic/module-graph fallback ONLY if this file had parse/elaboration errors
    //    (caller already checked `allow_errors`).
    if had_errors {
        let covered: BTreeSet<(u32, u32)> = out
            .iter()
            .filter(|u| u.path == entry.path)
            .map(|u| (u.span.start, u.span.end))
            .collect();
        let other_decl_spans: BTreeSet<(u32, u32)> = if !is_def_file {
            entry
                .decls
                .iter()
                .filter(|d| d.name == *short)
                .map(|d| (d.name_span.start, d.name_span.end))
                .collect()
        } else {
            BTreeSet::new()
        };
        for tok in &ast.tokens {
            if tok.kind != Kind::Ident || &text[tok.span] != short {
                continue;
            }
            if covered.contains(&(tok.span.start, tok.span.end)) {
                continue;
            }
            if is_def_file && tok.span == *name_span {
                continue;
            }
            if other_decl_spans.contains(&(tok.span.start, tok.span.end)) {
                continue;
            }
            // Skip tokens inside import statements (handled above).
            if entry
                .imports
                .iter()
                .any(|im| im.span.start <= tok.span.start && tok.span.end <= im.span.end)
            {
                continue;
            }
            // Skip tokens that resolve to a local binder.
            if dot_member_at(text, tok.span.start).is_none()
                && find_local_binder(ast, tok.span.start, short).is_some()
            {
                continue;
            }
            let full_here = path_at(text, tok.span.start).unwrap_or_default();
            let compatible = full_here == *short
                || full_here == *qualified
                || full_here.ends_with(&format!("::{qualified}"))
                || (*kind == DeclKind::Field && dot_member_at(text, tok.span.start).is_some())
                || (matches!(*kind, DeclKind::Method) && dot_member_at(text, tok.span.start).is_some());
            if compatible {
                let ukind = if dot_member_at(text, tok.span.start).is_some() {
                    UsageKind::DotMember
                } else {
                    UsageKind::Reference
                };
                out.push(Usage {
                    path: entry.path.clone(),
                    span: tok.span,
                    full_span: full_path_span_at(text, tok.span.start).unwrap_or(tok.span),
                    kind: ukind,
                });
            }
        }
    }
}

fn collect_recursive_self_calls(
    ast: &Ast<'_>,
    decl_span: Span,
    name_span: Span,
    qualified: &str,
    short: &str,
    path: &std::path::Path,
    out: &mut Vec<Usage>,
) {
    for expr in &ast.exprs {
        if expr.span.start < decl_span.start || expr.span.end > decl_span.end {
            continue;
        }
        let Expr::Path(parts) = &expr.kind else { continue };
        let (Some(first), Some(last)) = (parts.first(), parts.last()) else {
            continue;
        };
        if last.span == name_span {
            continue;
        }
        let spelled = parts
            .iter()
            .map(|n| ast[n.kind])
            .collect::<Vec<_>>()
            .join("::");
        if spelled != short && spelled != qualified {
            continue;
        }
        if parts.len() == 1 && find_local_binder(ast, first.span.start, short).is_some() {
            continue;
        }
        let full = Span {
            start: first.span.start,
            end: last.span.end,
        };
        out.push(Usage {
            path: path.to_path_buf(),
            span: last.span,
            full_span: full,
            kind: UsageKind::Reference,
        });
    }
}

fn collect_type_header_usages(
    ast: &Ast<'_>,
    roots: &[DeclId],
    scope: &str,
    target_qual: &str,
    path: &std::path::Path,
    out: &mut Vec<Usage>,
) {
    for &id in roots {
        let decl = &ast[id];
        match &decl.kind.item {
            Item::Namespace(ns, children) => {
                let ns_name = ast[ns.kind];
                if ns_name == "section" {
                    collect_type_header_usages(ast, children, scope, target_qual, path, out);
                } else {
                    let here = format!("{scope}{ns_name}");
                    if here == target_qual {
                        out.push(Usage {
                            path: path.to_path_buf(),
                            span: ns.span,
                            full_span: ns.span,
                            kind: UsageKind::NamespaceHeader,
                        });
                    }
                    let next = format!("{here}::");
                    collect_type_header_usages(ast, children, &next, target_qual, path, out);
                }
            }
            Item::Mutual(ids) => {
                collect_type_header_usages(ast, ids, scope, target_qual, path, out);
            }
            Item::Fn(h, ..)
            | Item::Theorem(h, ..)
            | Item::Axiom(h, ..)
            | Item::Struct(h, ..)
            | Item::Inductive(h, ..)
            | Item::Coinductive(h, ..) => {
                let qparts = qualifier_of(ast, h.name);
                if !qparts.is_empty() {
                    let mut built = scope.to_owned();
                    for (idx, part) in qparts.iter().enumerate() {
                        if idx > 0 {
                            built.push_str("::");
                        }
                        built.push_str(ast[part.kind]);
                        if built == target_qual {
                            let full_span = Span {
                                start: qparts[0].span.start,
                                end: part.span.end,
                            };
                            out.push(Usage {
                                path: path.to_path_buf(),
                                span: part.span,
                                full_span,
                                kind: UsageKind::QualifierPrefix,
                            });
                            break;
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

pub fn collect_field_site_spans(ast: &Ast<'_>) -> (BTreeSet<u32>, BTreeSet<u32>) {
    let mut lit = BTreeSet::new();
    let mut pat = BTreeSet::new();
    for e in &ast.exprs {
        if let Expr::Call(_, args) = &e.kind {
            for a in args {
                if let Some(n) = a.kind.name {
                    lit.insert(n.span.start);
                }
            }
        }
    }
    for p in &ast.patterns {
        if let Pattern::Field(n, _) = &p.kind {
            pat.insert(n.span.start);
        }
    }
    (lit, pat)
}

fn leaf_segment_span(text: &str, full: Span) -> Span {
    let Some(slice) = text.get(full.start as usize..full.end as usize) else {
        return full;
    };
    match slice.rfind("::") {
        Some(idx) => Span {
            start: full.start + (idx + 2) as u32,
            end: full.end,
        },
        None => full,
    }
}

fn find_type_prefix_segment(
    text: &str,
    full: Span,
    qualified: &str,
    short: &str,
) -> Option<Span> {
    let slice = text.get(full.start as usize..full.end as usize)?;
    // Look for `qualified::` inside `slice` first, then `short::`.
    for needle in [qualified, short] {
        let with_sep = format!("{needle}::");
        if let Some(pos) = slice.find(&with_sep) {
            let valid_before = pos == 0 || slice[..pos].ends_with("::");
            if valid_before {
                let start = full.start + pos as u32;
                let end = start + needle.len() as u32;
                return Some(Span { start, end });
            }
        }
    }
    None
}

fn full_path_span_at(source: &str, pos: u32) -> Option<Span> {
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
    while start < end && source.as_bytes()[start] == b':' {
        start += 1;
    }
    while end > start && source.as_bytes()[end - 1] == b':' {
        end -= 1;
    }
    (start < end).then_some(Span {
        start: start as u32,
        end: end as u32,
    })
}

pub fn sort_and_dedup_usages(usages: &mut Vec<Usage>) {
    usages.sort_by(|a, b| {
        (&a.path, a.span.start, a.span.end, a.kind).cmp(&(&b.path, b.span.start, b.span.end, b.kind))
    });
    // Prefer higher-precision kind (Declaration/ImportSelection/Reference over duplicate span).
    let mut deduped: BTreeMap<(PathBuf, u32, u32), Usage> = BTreeMap::new();
    for u in usages.drain(..) {
        let key = (u.path.clone(), u.span.start, u.span.end);
        deduped.entry(key).or_insert(u);
    }
    *usages = deduped.into_values().collect();
}

#[cfg(test)]
mod tests {
    use super::contains_any_ident;

    #[test]
    fn tier0_ident_filter_respects_word_boundaries_and_comments() {
        let needles = vec!["leb".to_owned(), "same".to_owned()];

        assert!(contains_any_ident("fn f(a, b: Nat) -> Bool { leb(a, b) }", &needles, false));
        assert!(contains_any_ident("fn f(a: Nat) -> Bool { a.same(1) }", &needles, false));
        assert!(contains_any_ident("import std::num::nat::{ leb };", &needles, false));
        assert!(contains_any_ident("fn f(a: Nat) -> String { f\"eq={same(a, 0)}\" }", &needles, false));

        // Substrings inside larger identifiers or primed names do not match.
        assert!(!contains_any_ident("theorem t: le_of_leb(a, b) { same_sound(a) }", &needles, false));
        assert!(!contains_any_ident("fn f(same': Nat) -> Nat { same' }", &needles, false));
        assert!(!contains_any_ident("fn f() -> String { \"same leb\" }", &needles, false));

        // Comments are skipped unless `include_comments` is set.
        assert!(!contains_any_ident("// use leb or same here\nfn f(x: Nat) -> Nat { x }", &needles, false));
        assert!(contains_any_ident("// use leb or same here\nfn f(x: Nat) -> Nat { x }", &needles, true));
        assert!(!contains_any_ident("// see le_of_leb and same_sound\nfn f(x: Nat) -> Nat { x }", &needles, true));
    }
}
