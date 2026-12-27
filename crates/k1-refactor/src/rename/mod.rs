//! Pure rename planning (`plan_rename`, `plan_batch_rename`, `plan_prefix_rename`),
//! supporting local renames (with punning), global renames, move-into-namespace,
//! type rename cascades, `--to-method` dot-call rewriting, scope-collision checks,
//! opt-in `--comments`, unified diffs, and atomic application.
use crate::resolve::{PrecomputedInfo, resolve_slot_name, resolve_target};
use crate::scope::{Found, LocalScopes, ScopeView, enclosing_scope_at};
use crate::usages::{
    ElaboratedFile, collect_field_site_spans, collect_global_usages_in_file_with_ast,
    elaborate_candidates_with_extra, find_usages_resolved, sort_and_dedup_usages,
};
use crate::workspace::{FileEntry, WorkspaceSnapshot, type_head_name};
use crate::{
    DeclKind, RefactorError, RefactorPlan, RenameOptions, RenameSummary, ResolvedTarget, TargetSpec,
    TextEdit, UsageKind,
};
use heather_elab_v2_arena::InfoKind;
use heather_k1_modules::editor::{FileInfo, Severity, Stop, collect_file_info};
use heather_k1_modules::files;
use heather_syntax_v2::{Ast, DeclId, Expr, ExprId, Item, Kind, Pattern, Span, lex, parse_file};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};

mod plan;
mod to_method;
mod edits;
mod diff;

pub use edits::apply_edits_to_str;
use plan::*;
use to_method::*;
use edits::*;
use diff::*;

#[derive(Clone, Debug)]
pub(super) struct PlannedGlobal {
    pub(super) target: ResolvedTarget,
    /// Defining module.
    pub(super) module: String,
    /// Defining file.
    pub(super) def_path: PathBuf,
    pub(super) old_qualified: String,
    pub(super) old_short: String,
    pub(super) old_owner: Option<String>,
    pub(super) new_qualified: String,
    pub(super) new_short: String,
    pub(super) new_owner: Option<String>,
    /// What to write in the declaration header (`name_span` vs `qualified_name_span`).
    pub(super) header_span: Span,
    pub(super) header_text: String,
    pub(super) kind: DeclKind,
    pub(super) bare_ctor: bool,
    pub(super) ns_prefix: String,
    pub(super) decl_full_span: Span,
    pub(super) moved_namespace: bool,
    pub(super) first_explicit_param_type: Option<String>,
}

/// Ensure `file_info_cache` holds a `FileInfo` for `canon`, elaborating it at
/// most once across a batch rename.
pub(super) fn ensure_cached_file_info(
    snapshot: &WorkspaceSnapshot,
    canon: &Path,
    allow_errors: bool,
    file_info_cache: &mut HashMap<PathBuf, FileInfo>,
    warnings: &mut Vec<String>,
) -> Result<(), RefactorError> {
    if file_info_cache.contains_key(canon) {
        return Ok(());
    }
    let Some(entry) = snapshot.file(canon) else {
        return Ok(());
    };
    let info = collect_file_info(
        &snapshot.cache,
        &entry.path,
        &entry.text,
        &snapshot.roots,
        &snapshot.overlays,
        &Stop::default(),
    );
    if info.has_errors() {
        let first = info
            .diagnostics
            .iter()
            .find(|d| d.severity == Severity::Error)
            .unwrap();
        let rendered = files::diagnostic(&files::label(&entry.path), &entry.text, first.span, &first.message);
        if !allow_errors {
            return Err(RefactorError::BrokenFile {
                path: entry.path.clone(),
                message: rendered,
            });
        }
        warnings.push(format!(
            "{}: elaboration had errors; falling back to partial/syntactic resolution ({})",
            files::label(&entry.path),
            first.message
        ));
    }
    file_info_cache.insert(entry.path.clone(), info);
    Ok(())
}

/// Plan a single rename.
pub fn plan_rename(
    snapshot: &mut WorkspaceSnapshot,
    target: &TargetSpec,
    new_name: &str,
    opts: &RenameOptions,
    precomputed: Option<PrecomputedInfo<'_>>,
) -> Result<RefactorPlan, RefactorError> {
    let mut file_info_cache: HashMap<PathBuf, FileInfo> = HashMap::new();
    let mut warnings = Vec::new();
    let target_canon = if precomputed.is_none() {
        match target {
            TargetSpec::Location { path, .. } | TargetSpec::ByteOffset { path, .. } => {
                let canon = snapshot.ensure_file(path)?;
                ensure_cached_file_info(
                    snapshot,
                    &canon,
                    opts.allow_errors,
                    &mut file_info_cache,
                    &mut warnings,
                )?;
                Some(canon)
            }
            TargetSpec::SymbolPath { .. } => None,
        }
    } else {
        None
    };
    let effective_pre = precomputed.or_else(|| {
        target_canon.as_ref().and_then(|c| {
            file_info_cache.get(c).map(|info| PrecomputedInfo {
                path: c.as_path(),
                items: &info.items,
                slots: &info.slots,
                module_name: &info.module_name,
            })
        })
    });
    let (resolved, w) = resolve_target(snapshot, target, opts.allow_errors, effective_pre)?;
    warnings.extend(w);
    match resolved {
        ResolvedTarget::Local { .. } => {
            let local_pre = precomputed.or_else(|| {
                target_canon.as_ref().and_then(|c| {
                    file_info_cache
                        .get(c)
                        .filter(|info| !info.has_errors())
                        .map(|info| PrecomputedInfo {
                            path: c.as_path(),
                            items: &info.items,
                            slots: &info.slots,
                            module_name: &info.module_name,
                        })
                })
            });
            let mut plan = plan_local_rename(snapshot, &resolved, new_name, opts, local_pre)?;
            warnings.extend(plan.warnings);
            plan.warnings = warnings;
            Ok(plan)
        }
        ResolvedTarget::Global { .. } => {
            let mut plan = plan_global_batch(
                snapshot,
                vec![(resolved, new_name.to_owned())],
                opts,
                &mut file_info_cache,
            )?;
            warnings.extend(plan.warnings);
            plan.warnings = warnings;
            Ok(plan)
        }
    }
}

/// Plan a batch of `(target, new_name)` renames in one atomic pass.
pub fn plan_batch_rename(
    snapshot: &mut WorkspaceSnapshot,
    specs: &[(TargetSpec, String)],
    opts: &RenameOptions,
) -> Result<RefactorPlan, RefactorError> {
    if specs.is_empty() {
        return Err(RefactorError::InvalidTarget("empty batch rename list".into()));
    }
    let mut warnings = Vec::new();
    let mut locals = Vec::new();
    let mut globals = Vec::new();
    let mut file_info_cache: HashMap<PathBuf, FileInfo> = HashMap::new();
    for (spec, new_name) in specs {
        let canon_opt = match spec {
            TargetSpec::Location { path, .. } | TargetSpec::ByteOffset { path, .. } => {
                let canon = snapshot.ensure_file(path)?;
                ensure_cached_file_info(
                    snapshot,
                    &canon,
                    opts.allow_errors,
                    &mut file_info_cache,
                    &mut warnings,
                )?;
                Some(canon)
            }
            TargetSpec::SymbolPath { .. } => None,
        };
        let pre = canon_opt.as_ref().and_then(|c| {
            file_info_cache.get(c).map(|info| PrecomputedInfo {
                path: c.as_path(),
                items: &info.items,
                slots: &info.slots,
                module_name: &info.module_name,
            })
        });
        let (resolved, w) = resolve_target(snapshot, spec, opts.allow_errors, pre)?;
        warnings.extend(w);
        match resolved {
            ResolvedTarget::Local { .. } => locals.push((resolved, new_name.clone())),
            ResolvedTarget::Global { .. } => globals.push((resolved, new_name.clone())),
        }
    }

    let mut merged_edits: BTreeMap<PathBuf, Vec<TextEdit>> = BTreeMap::new();
    let mut summary = RenameSummary::default();

    // Plan locals first while `file_info_cache` still holds any cached `FileInfo`s,
    // then hand ownership of the cache entries to `plan_global_batch`.
    for (loc, new_name) in locals {
        let pre = match &loc {
            ResolvedTarget::Local { path, .. } => file_info_cache
                .get(path)
                .filter(|info| !info.has_errors())
                .map(|info| PrecomputedInfo {
                    path: path.as_path(),
                    items: &info.items,
                    slots: &info.slots,
                    module_name: &info.module_name,
                }),
            ResolvedTarget::Global { .. } => None,
        };
        let lplan = plan_local_rename(snapshot, &loc, &new_name, opts, pre)?;
        warnings.extend(lplan.warnings);
        summary.targets_renamed += lplan.summary.targets_renamed;
        summary.comments_updated += lplan.summary.comments_updated;
        for (p, edits) in lplan.edits {
            merged_edits.entry(p).or_default().extend(edits);
        }
    }
    if !globals.is_empty() {
        let gplan = plan_global_batch(snapshot, globals, opts, &mut file_info_cache)?;
        warnings.extend(gplan.warnings);
        summary.targets_renamed += gplan.summary.targets_renamed;
        summary.dot_calls_rewritten += gplan.summary.dot_calls_rewritten;
        summary.comments_updated += gplan.summary.comments_updated;
        for (p, edits) in gplan.edits {
            merged_edits.entry(p).or_default().extend(edits);
        }
    }

    finalize_plan(snapshot, merged_edits, warnings, summary)
}

/// Plan a prefix rename (`--prefix old_=Ns:: --in <file>`) in one atomic pass.
pub fn plan_prefix_rename(
    snapshot: &mut WorkspaceSnapshot,
    old_prefix: &str,
    new_prefix: &str,
    in_filter: &str,
    opts: &RenameOptions,
) -> Result<RefactorPlan, RefactorError> {
    if old_prefix.is_empty() {
        return Err(RefactorError::InvalidNewName("prefix cannot be empty".into()));
    }
    let p = Path::new(in_filter);
    if p.is_file() {
        let _ = snapshot.ensure_file(p);
    }
    let modules = snapshot.filter_modules(in_filter);
    if modules.is_empty() {
        return Err(RefactorError::NotFound(format!(
            "--in `{in_filter}` matched no module or file in the workspace"
        )));
    }
    let mut specs: Vec<(TargetSpec, String)> = Vec::new();
    for m in &modules {
        let Some(entry) = snapshot.module_file(m) else { continue };
        for d in &entry.decls {
            // Skip fields/constructors (they belong to their parent type).
            if matches!(d.kind, DeclKind::Field | DeclKind::Constructor) {
                continue;
            }
            if d.name.len() > old_prefix.len() && d.name.starts_with(old_prefix) {
                let tail = &d.name[old_prefix.len()..];
                let new_name = format!("{new_prefix}{tail}");
                let target = TargetSpec::SymbolPath {
                    path: format!("{}::{}", entry.module, d.qualified),
                    in_filter: Some(entry.module.clone()),
                };
                specs.push((target, new_name));
            }
        }
    }
    if specs.is_empty() {
        return Err(RefactorError::NotFound(format!(
            "no declarations starting with `{old_prefix}` found in `{in_filter}`"
        )));
    }
    plan_batch_rename(snapshot, &specs, opts)
}

pub fn validate_ident(name: &str) -> Result<(), RefactorError> {
    if name.is_empty() {
        return Err(RefactorError::InvalidNewName("new name cannot be empty".into()));
    }
    let toks = lex(name);
    if toks.len() == 2
        && toks[0].kind == Kind::Ident
        && toks[1].kind == Kind::Eof
        && toks[0].span.start == 0
        && toks[0].span.end as usize == name.len()
    {
        Ok(())
    } else {
        Err(RefactorError::InvalidNewName(format!(
            "`{name}` is not a valid Heather identifier"
        )))
    }
}

pub fn validate_path(name: &str) -> Result<(), RefactorError> {
    if name.is_empty() || name.starts_with("::") || name.ends_with("::") {
        return Err(RefactorError::InvalidNewName(format!(
            "`{name}` is not a valid symbol path"
        )));
    }
    for seg in name.split("::") {
        validate_ident(seg)?;
    }
    Ok(())
}

