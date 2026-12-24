//! Incremental, declaration-by-declaration checking for an editor buffer.
//!
//! - Pinned upstream segments and import metadata are reused across edits while
//!   imports and imported buffers do not change; upstream source files are not
//!   re-parsed unless an edit demands a previously unloaded import slot.
//! - Periodic `Module::copy` checkpoints (including checkpoint 0 right after
//!   initial imports are loaded) let edits skip untouched prefix declarations.
//! - Untouched theorems in a fast-forwarded prefix are restated via `state()`
//!   (preserving proof-inferred universe specialization) rather than re-proved.
//! - A proof-only edit to a theorem (including polymorphic `<α>` theorems whose
//!   elaborated statement `(univ_params, ty)` is unchanged) stops immediately
//!   after that theorem and reuses cached diagnostics for everything after it.
//! - Cooperative cancellation (`heather_k1::cancel`) stops out-of-date checks
//!   without corrupting the previous completed session state.
use super::*;
use heather_elab_v2_arena::{Checked, InfoItem};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering::Relaxed};
use std::time::{Duration, Instant};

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
    pub unused_imports: Vec<(String, s::Span)>,
    pub checked_decls: usize,
    pub direct_imports: Vec<PathBuf>,
    /// True if checking was stopped early by an external cancellation flag.
    pub cancelled: bool,
}

/// Reported right before elaborating each declaration root so a supervisor can
/// identify which declaration caused an out-of-memory abort or timeout.
pub struct DeclNotice<'a> {
    pub hash: Hash,
    pub name: &'a str,
    pub span: s::Span,
}

/// Per-file cancellation & timeout controls for `EditorSession::check`.
#[derive(Clone)]
pub struct CheckControl {
    /// Set externally when a newer edit arrives.
    pub superseded: Arc<AtomicBool>,
    /// Per-declaration wall-clock timeout (None for no timeout).
    pub decl_timeout: Option<Duration>,
}

impl Default for CheckControl {
    fn default() -> Self {
        Self {
            superseded: Arc::new(AtomicBool::new(false)),
            decl_timeout: None,
        }
    }
}

const CHECKPOINT_STRIDE: usize = 8;
const MAX_CHECKPOINTS: usize = 32;

struct PinnedUpstream {
    module_name: String,
    import_key: Vec<(String, bool, Option<BTreeSet<String>>)>,
    upstream_fingerprint: Hash,
    discovery_errors: Vec<(s::Span, String)>,
    upstream: Vec<files::Source>,
    direct_imports: Vec<(String, s::Span)>,
    direct_import_paths: Vec<PathBuf>,
    build: Build,
    order: Vec<String>,
    slots: Vec<Symbol>,
    slot_names: HashSet<String>,
    view: RegistryView,
    tactic_names: BTreeSet<String>,
    implied_runs: Vec<(String, Vec<String>)>,
}

struct Checkpoint {
    /// State right BEFORE elaborating declaration root `root_index`.
    root_index: usize,
    module: Module,
    loaded_slots: Vec<bool>,
    broken_names: BTreeSet<String>,
    has_bool_taut: bool,
}

#[derive(Clone)]
struct RelativeDiagnostic {
    start_offset: u32,
    end_offset: u32,
    severity: Severity,
    message: String,
}

#[derive(Clone)]
struct CachedRoot {
    token_hash: Hash,
    raw_hash: Hash,
    sig_hash: Hash,
    is_theorem: bool,
    stmt_known: Option<(u16, Expr)>,
    stmt_hash: Option<Hash>,
    failed: bool,
    slot_delta: usize,
    loaded_changed: bool,
    diagnostics: Vec<RelativeDiagnostic>,
}

struct FileState {
    header_key: Hash,
    can_short_circuit_proofs: bool,
    uses_grind: bool,
    skip: BTreeSet<Hash>,
    checkpoints: Vec<Checkpoint>,
    roots: Vec<CachedRoot>,
}

/// Incremental checking state for one open editor buffer.
#[derive(Default)]
pub struct EditorSession {
    upstream: Option<PinnedUpstream>,
    state: Option<FileState>,
    info_cache: Option<(usize, Hash, Vec<InfoItem>)>,
}

/// One-shot stateless check (fresh open, no retained checkpoints).
pub fn check_document(
    cache: &Path,
    path: &Path,
    text: &str,
    roots: &files::Roots,
    overlays: &BTreeMap<PathBuf, String>,
    skip: &BTreeSet<Hash>,
    on_decl: &mut dyn FnMut(DeclNotice<'_>),
) -> CheckResult {
    let mut session = EditorSession::default();
    session.check(cache, path, text, roots, overlays, skip, &CheckControl::default(), on_decl)
}

/// Fast `Load` used when resuming from a checkpoint without rebuilding `lazy::Index`:
/// if no declaration demands an unloaded slot, zero upstream files are parsed.
struct DemandProbe {
    slots: Vec<bool>,
    needed_index: bool,
}

impl Load for DemandProbe {
    fn slots(&self) -> &[bool] { &self.slots }
    fn supply(&mut self, m: &mut Module, _published: bool) -> Result<bool> {
        let wanted = m.take_wanted();
        if wanted.is_empty() {
            return Ok(false);
        }
        self.needed_index = true;
        Err(invalid("need index"))
    }
}

impl EditorSession {
    /// Drop cached checkpoints and pinned imports (e.g. on close or config change).
    pub fn clear(&mut self) {
        self.upstream = None;
        self.state = None;
        self.info_cache = None;
    }

    /// Upstream module sources pinned by the latest check (for hover docs and navigation).
    pub fn upstream_sources(&self) -> &[files::Source] {
        self.upstream.as_ref().map_or(&[], |p| &p.upstream)
    }

    /// Resolved direct imports `(module_name, span, path)` from the latest check.
    pub fn direct_import_targets(&self) -> Vec<(String, s::Span, PathBuf)> {
        let Some(p) = &self.upstream else { return Vec::new() };
        p.direct_imports
            .iter()
            .filter_map(|(name, span)| {
                let src = p.upstream.iter().find(|s| s.name == *name)?;
                Some((name.clone(), *span, src.path.clone()))
            })
            .collect()
    }

    /// Collect on-demand info items (goals, types, block scopes) for the
    /// declaration containing UTF-8 byte offset `pos`. Re-elaborates only that
    /// single declaration from its preceding checkpoint and caches the result
    /// until that declaration's text changes.
    pub fn info_at(&mut self, text: &str, pos: u32) -> &[InfoItem] {
        let mut decl_ast = scoped_ast(text);
        decl_ast.errors.clear();
        let decl_roots: Vec<s::DeclId> = decl_ast
            .roots
            .iter()
            .copied()
            .filter(|&r| !matches!(decl_ast[leaf(&decl_ast, r).1].kind.item, Item::Import(_)))
            .collect();
        decl_ast.roots = decl_roots.clone();

        let Some(k) = decl_roots.iter().position(|&r| {
            let sp = decl_ast[r].span;
            sp.start <= pos && pos <= sp.end
        }) else {
            return &[];
        };
        let target_span = decl_ast[decl_roots[k]].span;
        let raw_hash = digest(text[target_span].as_bytes());
        if self
            .info_cache
            .as_ref()
            .is_some_and(|(idx, h, _)| *idx == k && *h == raw_hash)
        {
            return &self.info_cache.as_ref().unwrap().2;
        }

        let Some(st) = &self.state else { return &[] };
        let max_cp = if st.uses_grind { 0 } else { k };
        let Some(cp) = st.checkpoints.iter().rfind(|cp| cp.root_index <= max_cp) else {
            return &[];
        };

        let items = self.elaborate_single_with_info(text, &decl_ast, &decl_roots, k, cp);
        self.info_cache = Some((k, raw_hash, items));
        &self.info_cache.as_ref().unwrap().2
    }

    fn elaborate_single_with_info(
        &self,
        text: &str,
        decl_ast: &s::Ast<'_>,
        decl_roots: &[s::DeclId],
        target_k: usize,
        cp: &Checkpoint,
    ) -> Vec<InfoItem> {
        let Some(st) = &self.state else { return Vec::new() };
        let mut work_ast = decl_ast.clone();
        let mut m = cp.module.copy();
        let mut probe = DemandProbe {
            slots: cp.loaded_slots.clone(),
            needed_index: false,
        };
        if let Ok(items) = run_single_info(
            &mut work_ast,
            decl_ast,
            decl_roots,
            cp.root_index,
            target_k,
            st,
            &mut m,
            &mut probe,
        ) {
            return items;
        }
        if !probe.needed_index {
            return Vec::new();
        }
        // Fallback if the declaration demanded an unloaded import slot.
        let Some(pinned) = &self.upstream else { return Vec::new() };
        let Ok(upstream_project) = pinned
            .upstream
            .iter()
            .map(|src| {
                let mut u = Unit::parse(&src.text)?;
                u.label = files::label(&src.path);
                u.imports.clone_from(&src.imports);
                Ok((src.name.clone(), u))
            })
            .collect::<Result<Project<'_>>>()
        else {
            return Vec::new();
        };
        let Ok((slots, deps)) = import_plan(&pinned.order, &upstream_project, &pinned.build.modules) else {
            return Vec::new();
        };
        let Ok(idx) = lazy::Index::new(&deps, &slots, None, &pinned.view) else {
            return Vec::new();
        };
        let fork = Fork {
            module: cp.module.copy(),
            slots: cp.loaded_slots.clone(),
            next: cp.root_index,
        };
        idx.within_ast(&pinned.module_name, text, decl_ast, &[], Some(fork), |start, m, load| {
            let mut w = decl_ast.clone();
            run_single_info(&mut w, decl_ast, decl_roots, start, target_k, st, m, load)
        })
        .map(|f| f.value)
        .unwrap_or_default()
    }

    /// Check `text` incrementally against pinned imports and checkpoints.
    pub fn check(
        &mut self,
        cache: &Path,
        path: &Path,
        text: &str,
        roots: &files::Roots,
        overlays: &BTreeMap<PathBuf, String>,
        skip: &BTreeSet<Hash>,
        control: &CheckControl,
        on_decl: &mut dyn FnMut(DeclNotice<'_>),
    ) -> CheckResult {
        let mut diagnostics = Vec::new();
        if control.superseded.load(Relaxed) {
            return CheckResult { cancelled: true, ..Default::default() };
        }
        if text.len() > u32::MAX as usize {
            diagnostics.push(Diagnostic {
                span: s::Span { start: 0, end: 0 },
                severity: Severity::Error,
                message: "source exceeds 32-bit span limit".into(),
            });
            return CheckResult { diagnostics, ..Default::default() };
        }

        let full_ast = scoped_ast(text);
        let discovery = match files::discover_for_editor_ast(path, text, &full_ast, roots, overlays) {
            Ok(d) => d,
            Err(msg) => {
                diagnostics.push(Diagnostic {
                    span: s::Span { start: 0, end: 0 },
                    severity: Severity::Error,
                    message: msg,
                });
                return CheckResult { diagnostics, ..Default::default() };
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

        for err in &full_ast.errors {
            diagnostics.push(Diagnostic {
                span: err.span,
                severity: Severity::Error,
                message: err.describe(text),
            });
        }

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

        let mut import_key = Vec::with_capacity(discovery.direct_imports.len());
        let mut valid_filters_by_span = BTreeMap::new();
        for (dep, span) in &discovery.direct_imports {
            let f = import_filters
                .remove(&(span.start, span.end))
                .unwrap_or(Filter { export: false, selection: None });
            import_key.push((dep.clone(), f.export, f.selection.clone()));
            valid_filters_by_span.insert((span.start, span.end), f);
        }
        let upstream_fingerprint = fingerprint_upstream(&discovery.upstream);

        let reuse_upstream = self.upstream.as_ref().is_some_and(|pinned| {
            pinned.module_name == discovery.module_name
                && pinned.import_key == import_key
                && pinned.upstream_fingerprint == upstream_fingerprint
                && pinned.discovery_errors == discovery.errors
        });

        if !reuse_upstream {
            self.state = None;
            let built = if discovery.upstream.is_empty() {
                Ok(Build::default())
            } else {
                let _guard = heather_k1::cancel::scope(control.superseded.clone(), None);
                build_files(cache, &discovery.upstream)
            };
            if control.superseded.load(Relaxed) {
                return CheckResult { cancelled: true, direct_imports: direct_import_paths, ..Default::default() };
            }
            let build = match built {
                Ok(b) => b,
                Err(err) => {
                    self.upstream = None;
                    let span = discovery
                        .direct_imports
                        .first()
                        .map_or(s::Span { start: 0, end: 0 }, |(_, s)| *s);
                    diagnostics.push(Diagnostic {
                        span,
                        severity: Severity::Error,
                        message: err.to_string(),
                    });
                    return CheckResult {
                        diagnostics,
                        unused_imports: Vec::new(),
                        checked_decls: 0,
                        direct_imports: direct_import_paths,
                        cancelled: false,
                    };
                }
            };
            let pinned = match build_pinned_upstream(
                discovery,
                import_key,
                upstream_fingerprint,
                direct_import_paths.clone(),
                build,
            ) {
                Ok(p) => p,
                Err((span, msg)) => {
                    self.upstream = None;
                    diagnostics.push(Diagnostic { span, severity: Severity::Error, message: msg });
                    return CheckResult { diagnostics, direct_imports: direct_import_paths, ..Default::default() };
                }
            };
            self.upstream = Some(pinned);
        } else if let Some(pinned) = &mut self.upstream {
            pinned.direct_imports = discovery.direct_imports;
        }

        let pinned = self.upstream.as_ref().unwrap();
        let mut valid_imports = Vec::new();
        let mut valid_filters = Vec::new();
        let mut valid_spans = Vec::new();
        for (dep, span) in &pinned.direct_imports {
            if !pinned.build.modules.contains_key(dep.as_str()) {
                continue;
            }
            valid_imports.push(dep.clone());
            valid_spans.push(*span);
            valid_filters.push(
                valid_filters_by_span
                    .remove(&(span.start, span.end))
                    .unwrap_or(Filter { export: false, selection: None }),
            );
        }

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
            &pinned.build.modules,
            &pinned.slots,
            &mut vis_errors,
        );
        for (span, message) in vis_errors {
            diagnostics.push(Diagnostic { span, severity: Severity::Error, message });
        }

        let mut decl_ast = full_ast;
        decl_ast.errors.clear();
        decl_ast.roots = decl_roots.clone();

        let root_infos: Vec<RootInfo> = decl_roots
            .iter()
            .map(|&root| compute_root_info(text, &decl_ast, root))
            .collect();

        let use_lazy = !pinned.slots.is_empty() && !has_derives;
        let (header_key, uses_grind_or_custom, uses_grind) =
            compute_header_key(pinned, text, &decl_ast, &own_names_owned, use_lazy, has_derives, scope.as_ref());
        let can_short_circuit = !uses_grind_or_custom && !has_derives;

        let prev_state = self.state.take();
        let usable = prev_state.as_ref().is_some_and(|st| {
            st.header_key == header_key
                && st.skip == *skip
                && !st.checkpoints.is_empty()
        });

        let plan = if usable {
            let st = prev_state.as_ref().unwrap();
            let first_diff = find_first_diff(&st.roots, &root_infos);
            let proof_only = can_short_circuit
                && st.can_short_circuit_proofs
                && root_infos.len() == st.roots.len()
                && first_diff < root_infos.len()
                && st.roots[first_diff + 1..]
                    .iter()
                    .zip(&root_infos[first_diff + 1..])
                    .all(|(old, new)| root_unchanged(old, new))
                && st.roots[first_diff].is_theorem
                && root_infos[first_diff].is_theorem
                && st.roots[first_diff].sig_hash == root_infos[first_diff].sig_hash
                && st.roots[first_diff].stmt_hash.is_some()
                && st.roots[first_diff].slot_delta == 1
                && !st.roots[first_diff].loaded_changed
                && !skip.contains(&st.roots[first_diff].token_hash)
                && !skip.contains(&root_infos[first_diff].token_hash);

            let max_cp_idx = if uses_grind || st.uses_grind { 0 } else { first_diff };
            let cp_pos = st
                .checkpoints
                .iter()
                .rposition(|cp| cp.root_index <= max_cp_idx);
            cp_pos.map(|pos| ResumePlan {
                cp_pos: pos,
                first_diff,
                proof_only,
            })
        } else {
            None
        };

        let on_decl_cell = std::cell::RefCell::new(on_decl);

        // Fast path: when resuming from a checkpoint, try elaborating directly
        // against `cp.module.copy()` without re-parsing any upstream files.
        // Only if a declaration demands an unloaded import slot do we build
        // `upstream_project` + `lazy::Index`.
        let mut fast_result: Option<Result<IncrementalPass>> = None;
        if let (Some(st), Some(p)) = (prev_state.as_ref(), plan.as_ref()) {
            let cp = &st.checkpoints[p.cp_pos];
            let mut m = cp.module.copy();
            if use_lazy {
                let mut probe = DemandProbe {
                    slots: cp.loaded_slots.clone(),
                    needed_index: false,
                };
                let res = elaborate_incremental(
                    text,
                    &decl_ast,
                    &root_infos,
                    &mut m,
                    &mut probe,
                    true,
                    skip,
                    control,
                    can_short_circuit,
                    uses_grind,
                    Some(st),
                    Some(p),
                    &mut |notice| (on_decl_cell.borrow_mut())(notice),
                );
                if !probe.needed_index {
                    fast_result = Some(res);
                }
            } else {
                fast_result = Some(elaborate_incremental(
                    text,
                    &decl_ast,
                    &root_infos,
                    &mut m,
                    &mut Everything,
                    false,
                    skip,
                    control,
                    can_short_circuit,
                    uses_grind,
                    Some(st),
                    Some(p),
                    &mut |notice| (on_decl_cell.borrow_mut())(notice),
                ));
            }
        }

        let run_result: Result<IncrementalPass> = match fast_result {
            Some(res) => res,
            None => {
                // Full path: parse pinned upstream units to construct `deps` and `lazy::Index`.
                let upstream_project: Project<'_> = match pinned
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
                        self.state = prev_state;
                        diagnostics.push(Diagnostic {
                            span: s::Span { start: 0, end: 0 },
                            severity: Severity::Error,
                            message: err.to_string(),
                        });
                        return CheckResult { diagnostics, direct_imports: pinned.direct_import_paths.clone(), ..Default::default() };
                    }
                };
                let (slots, deps) = match import_plan(&pinned.order, &upstream_project, &pinned.build.modules) {
                    Ok(pl) => pl,
                    Err(err) => {
                        self.state = prev_state;
                        diagnostics.push(Diagnostic {
                            span: s::Span { start: 0, end: 0 },
                            severity: Severity::Error,
                            message: err.to_string(),
                        });
                        return CheckResult { diagnostics, direct_imports: pinned.direct_import_paths.clone(), ..Default::default() };
                    }
                };
                let row_name_refs: Vec<&str> = own_names_owned.iter().map(String::as_str).collect();
                if use_lazy {
                    lazy::Index::new(&deps, &slots, scope.as_ref(), &pinned.view).and_then(|idx| {
                        let fork = plan.as_ref().map(|p| {
                            let cp = &prev_state.as_ref().unwrap().checkpoints[p.cp_pos];
                            Fork {
                                module: cp.module.copy(),
                                slots: cp.loaded_slots.clone(),
                                next: cp.root_index,
                            }
                        });
                        idx.within_ast(
                            &pinned.module_name,
                            text,
                            &decl_ast,
                            &row_name_refs,
                            fork,
                            |start_root, m, load| {
                                let active_plan = plan.as_ref().filter(|p| {
                                    let st = prev_state.as_ref().unwrap();
                                    start_root == st.checkpoints[p.cp_pos].root_index
                                });
                                elaborate_incremental(
                                    text,
                                    &decl_ast,
                                    &root_infos,
                                    m,
                                    load,
                                    true,
                                    skip,
                                    control,
                                    can_short_circuit,
                                    uses_grind,
                                    prev_state.as_ref(),
                                    active_plan,
                                    &mut |notice| (on_decl_cell.borrow_mut())(notice),
                                )
                            },
                        )
                        .map(|found| found.value)
                    })
                } else {
                    let implied_tactics = implied(&decl_ast, &deps);
                    let live = pinned.view.table("tactic").iter().any(|row| {
                        row.tactic().is_some_and(|(_, name)| {
                            let name = name.rsplit("::").next().unwrap();
                            decl_ast.symbols.contains(&name) || implied_tactics.contains(name)
                        })
                    });
                    with_imports(&pinned.module_name, &deps, &slots, None, live, &pinned.view, scope.as_ref())
                        .and_then(|mut m| {
                            elaborate_incremental(
                                text,
                                &decl_ast,
                                &root_infos,
                                &mut m,
                                &mut Everything,
                                false,
                                skip,
                                control,
                                can_short_circuit,
                                uses_grind,
                                None,
                                None,
                                &mut |notice| (on_decl_cell.borrow_mut())(notice),
                            )
                        })
                }
            }
        };

        match run_result {
            Ok(pass) => {
                if pass.cancelled {
                    self.state = prev_state;
                    return CheckResult {
                        cancelled: true,
                        direct_imports: pinned.direct_import_paths.clone(),
                        ..Default::default()
                    };
                }
                let mut new_checkpoints = Vec::new();
                if let (Some(mut st), Some(p)) = (prev_state, plan)
                    && !pass.restarted
                {
                    let keep_until = p.cp_pos + 1;
                    st.checkpoints.truncate(keep_until);
                    new_checkpoints = st.checkpoints;
                }
                for cp in pass.new_checkpoints {
                    if new_checkpoints.last().is_none_or(|last| last.root_index < cp.root_index) {
                        new_checkpoints.push(cp);
                    }
                }
                trim_checkpoints(&mut new_checkpoints);
                self.state = Some(FileState {
                    header_key,
                    can_short_circuit_proofs: can_short_circuit,
                    uses_grind,
                    skip: skip.clone(),
                    checkpoints: new_checkpoints,
                    roots: pass.cached_roots,
                });
                diagnostics.extend(pass.diagnostics);
                diagnostics.sort_by_key(|d| (d.span.start, d.span.end));
                let unused_imports = if diagnostics.is_empty() && !valid_imports.is_empty() {
                    detect_unused_imports(
                        text,
                        &decl_ast,
                        pinned,
                        &valid_imports,
                        &valid_filters,
                        &valid_spans,
                    )
                } else {
                    Vec::new()
                };
                CheckResult {
                    diagnostics,
                    unused_imports,
                    checked_decls: pass.checked_decls,
                    direct_imports: pinned.direct_import_paths.clone(),
                    cancelled: false,
                }
            }
            Err(err) => {
                self.state = prev_state;
                diagnostics.push(Diagnostic {
                    span: s::Span { start: 0, end: 0 },
                    severity: Severity::Error,
                    message: err.to_string(),
                });
                CheckResult {
                    diagnostics,
                    unused_imports: Vec::new(),
                    checked_decls: 0,
                    direct_imports: pinned.direct_import_paths.clone(),
                    cancelled: false,
                }
            }
        }
    }
}

/// Fast-forward `start..target_k` without recording, then elaborate `target_k`
/// with `record_info` enabled and return its harvested `InfoItem`s.
#[allow(clippy::too_many_arguments)]
fn run_single_info(
    work_ast: &mut s::Ast<'_>,
    base_ast: &s::Ast<'_>,
    decl_roots: &[s::DeclId],
    start: usize,
    target_k: usize,
    st: &FileState,
    m: &mut Module,
    load: &mut dyn Load,
) -> Result<Vec<InfoItem>> {
    for i in start..target_k {
        let root = decl_roots[i];
        let (_, id) = leaf(work_ast, root);
        if let Some(old) = st.roots.get(i)
            && st.can_short_circuit_proofs
            && old.is_theorem
            && !old.failed
            && old.slot_delta == 1
        {
            let known = old.stmt_known.as_ref().map(|(u, ty)| (*u, ty));
            state(work_ast, id, known);
            work_ast.roots.clear();
            work_ast.roots.push(root);
            if attempt_elab(m, load, work_ast, false)?.is_ok() {
                continue;
            }
            work_ast.decls[id.0 as usize] = base_ast.decls[id.0 as usize].clone();
        }
        work_ast.roots.clear();
        work_ast.roots.push(root);
        if attempt_elab(m, load, work_ast, false)?.is_err()
            && matches!(work_ast[id].kind.item, Item::Theorem(..))
        {
            state(work_ast, id, None);
            work_ast.roots.clear();
            work_ast.roots.push(root);
            let _ = attempt_elab(m, load, work_ast, false)?;
        }
    }
    let target_root = decl_roots[target_k];
    work_ast.roots.clear();
    work_ast.roots.push(target_root);
    m.set_recording_info(true);
    let res = attempt_elab(m, load, work_ast, false);
    let items = m.take_info();
    m.set_recording_info(false);
    // Propagate restarts (`Err(io::Error)`), but keep harvested info on elab failure!
    let _ = res?;
    Ok(items)
}

fn build_pinned_upstream(
    discovery: files::OverlayDiscovery,
    import_key: Vec<(String, bool, Option<BTreeSet<String>>)>,
    upstream_fingerprint: Hash,
    direct_import_paths: Vec<PathBuf>,
    build: Build,
) -> std::result::Result<PinnedUpstream, (s::Span, String)> {
    let upstream_project: Project<'_> = discovery
        .upstream
        .iter()
        .map(|src| {
            let mut u = Unit::parse(&src.text)?;
            u.label = files::label(&src.path);
            u.imports.clone_from(&src.imports);
            Ok((src.name.clone(), u))
        })
        .collect::<Result<_>>()
        .map_err(|e| (s::Span { start: 0, end: 0 }, e.to_string()))?;

    let mut seen_mods = BTreeSet::new();
    let mut order = Vec::new();
    for (dep, _) in &discovery.direct_imports {
        let Some(seg) = build.modules.get(dep.as_str()) else { continue };
        for module in seg.dependencies.iter().chain([dep]) {
            if seen_mods.insert(module.clone()) {
                order.push(module.clone());
            }
        }
    }

    let (slots, deps) = import_plan(&order, &upstream_project, &build.modules)
        .map_err(|e| (s::Span { start: 0, end: 0 }, e.to_string()))?;
    let view = collect_registry_view(&order, &build.modules, &slots).map_err(|msg| {
        let span = discovery
            .direct_imports
            .first()
            .map_or(s::Span { start: 0, end: 0 }, |(_, s)| *s);
        (span, msg)
    })?;

    let slot_names: HashSet<String> = slots
        .iter()
        .filter(|s| !s.name.starts_with('#'))
        .map(|s| s.text().to_owned())
        .collect();
    let tactic_names: BTreeSet<String> = view
        .table("tactic")
        .iter()
        .filter_map(|row| Some(row.tactic()?.1.rsplit("::").next()?.to_owned()))
        .collect();
    let implied_runs: Vec<(String, Vec<String>)> = deps
        .iter()
        .flat_map(|d| d.unit.runs.iter().map(|(k, v)| ((*k).to_owned(), v.clone())))
        .collect();

    drop(deps);
    drop(upstream_project);

    Ok(PinnedUpstream {
        module_name: discovery.module_name,
        import_key,
        upstream_fingerprint,
        discovery_errors: discovery.errors,
        upstream: discovery.upstream,
        direct_imports: discovery.direct_imports,
        direct_import_paths,
        build,
        order,
        slots,
        slot_names,
        view,
        tactic_names,
        implied_runs,
    })
}

fn compute_header_key(
    pinned: &PinnedUpstream,
    source: &str,
    ast: &s::Ast<'_>,
    own_names: &[String],
    use_lazy: bool,
    has_derives: bool,
    scope: Option<&HashSet<Symbol>>,
) -> (Hash, bool, bool) {
    let mut implied_tactics: HashSet<&str> = HashSet::default();
    if !pinned.implied_runs.is_empty() {
        let syms: HashSet<&str> = ast.symbols.iter().copied().collect();
        for (name, tactics) in &pinned.implied_runs {
            if syms.contains(name.as_str()) {
                implied_tactics.extend(tactics.iter().map(String::as_str));
            }
        }
    }
    let uses = |name: &str| ast.symbols.contains(&name) || implied_tactics.contains(name);
    let tokens: BTreeSet<&str> = ast.tokens.iter().map(|t| &source[t.span]).collect();
    let shifts = [("<", "<<"), (">", ">>")]
        .into_iter()
        .filter(|(half, _)| tokens.contains(half))
        .map(|s| s.1);
    let mut link_keys: BTreeSet<(&str, &str, &str)> = BTreeSet::new();
    for op in tokens.iter().copied().chain(shifts) {
        for row in pinned.view.designations(op) {
            link_keys.insert((row.op.as_str(), row.method_sym.as_str(), row.class_sym.as_str()));
        }
    }
    for op in tokens.iter().copied().flat_map(Module::declared_rows) {
        for row in pinned.view.designations(op) {
            link_keys.insert((row.op.as_str(), row.method_sym.as_str(), row.class_sym.as_str()));
        }
    }
    let tactics = !implied_tactics.is_empty()
        || Module::uses_tactics(ast, s::Span { start: 0, end: u32::MAX });
    let mut used_tactics: BTreeSet<&str> = BTreeSet::new();
    for &name in ast.symbols.iter().chain(&implied_tactics) {
        if pinned.tactic_names.contains(name) {
            used_tactics.insert(name);
        }
    }
    let live = !used_tactics.is_empty();
    let uses_read = uses("read");
    let arithmetic = ast.exprs.iter().any(|e| {
        matches!(
            e.kind,
            s::Expr::Binary(
                s::Binary::Add
                    | s::Binary::Mul
                    | s::Binary::Lt
                    | s::Binary::Le
                    | s::Binary::Gt
                    | s::Binary::Ge,
                ..
            )
        )
    });
    let measured = ["decreases", "while", "for"].iter().any(|t| tokens.contains(t));
    let uses_mut = tokens.contains("mut");
    let uses_grind = uses("grind");
    let registers_tactic = ast
        .decls
        .iter()
        .any(|d| matches!(d.kind.item, Item::Register(t, _) if ast[t.kind] == "tactic"));
    let uses_grind_or_custom = uses_grind || live || registers_tactic;

    let mut bytes = Vec::new();
    for flag in [
        use_lazy,
        has_derives,
        uses_read,
        uses("ground"),
        uses("ring"),
        uses("linarith"),
        tactics,
        arithmetic,
        measured,
        uses_mut,
        live,
        uses_grind,
        registers_tactic,
    ] {
        bytes.push(flag as u8);
    }
    for op in ["!", "&&", "||", "<=", "∧", "∨", "↔"] {
        bytes.push(tokens.contains(op) as u8);
    }
    bytes.extend((link_keys.len() as u64).to_le_bytes());
    for (op, m, c) in link_keys {
        field(&mut bytes, op.as_bytes());
        field(&mut bytes, m.as_bytes());
        field(&mut bytes, c.as_bytes());
    }
    bytes.extend((used_tactics.len() as u64).to_le_bytes());
    for t in used_tactics {
        field(&mut bytes, t.as_bytes());
    }
    let mut shadowed: BTreeSet<&str> = BTreeSet::new();
    for name in own_names {
        if pinned.slot_names.contains(name) {
            shadowed.insert(name.as_str());
        }
    }
    bytes.extend((shadowed.len() as u64).to_le_bytes());
    for name in shadowed {
        field(&mut bytes, name.as_bytes());
    }
    if let Some(scope) = scope {
        bytes.push(1);
        let mut syms: Vec<(&str, &str)> = scope.iter().map(|s| (s.module.as_str(), s.name.as_str())).collect();
        syms.sort_unstable();
        bytes.extend((syms.len() as u64).to_le_bytes());
        for (m, n) in syms {
            field(&mut bytes, m.as_bytes());
            field(&mut bytes, n.as_bytes());
        }
    } else {
        bytes.push(0);
    }
    (digest(&bytes), uses_grind_or_custom, uses_grind)
}

struct RootInfo {
    scope: String,
    name: String,
    span: s::Span,
    token_hash: Hash,
    raw_hash: Hash,
    sig_hash: Hash,
    is_theorem: bool,
}

struct ResumePlan {
    cp_pos: usize,
    first_diff: usize,
    proof_only: bool,
}

struct IncrementalPass {
    diagnostics: Vec<Diagnostic>,
    checked_decls: usize,
    cached_roots: Vec<CachedRoot>,
    new_checkpoints: Vec<Checkpoint>,
    restarted: bool,
    cancelled: bool,
}

#[allow(clippy::too_many_arguments)]
fn elaborate_incremental(
    source: &str,
    base_ast: &s::Ast<'_>,
    root_infos: &[RootInfo],
    m: &mut Module,
    load: &mut dyn Load,
    on_demand: bool,
    skip: &BTreeSet<Hash>,
    control: &CheckControl,
    can_short_circuit: bool,
    uses_grind: bool,
    prev_state: Option<&FileState>,
    plan: Option<&ResumePlan>,
    on_decl: &mut dyn FnMut(DeclNotice<'_>),
) -> Result<IncrementalPass> {
    let mut work_ast = base_ast.clone();
    let roots = std::mem::take(&mut work_ast.roots);
    let mut diagnostics = Vec::new();
    let mut cached_roots: Vec<CachedRoot> = Vec::with_capacity(roots.len());
    let mut new_checkpoints: Vec<Checkpoint> = Vec::new();
    let mut checked_decls = 0usize;

    let (start_idx, first_diff, mut broken_names, mut has_bool_taut, restarted) = match (prev_state, plan) {
        (Some(st), Some(p)) => {
            let cp = &st.checkpoints[p.cp_pos];
            for i in 0..p.first_diff {
                let old = &st.roots[i];
                let info = &root_infos[i];
                diagnostics.extend(reanchor_diagnostics(&old.diagnostics, info.span.start));
                if !old.failed {
                    checked_decls += 1;
                }
                cached_roots.push(old.clone());
            }
            (cp.root_index, p.first_diff, cp.broken_names.clone(), cp.has_bool_taut, false)
        }
        _ => {
            new_checkpoints.push(Checkpoint {
                root_index: 0,
                module: m.copy(),
                loaded_slots: load.slots().to_vec(),
                broken_names: BTreeSet::new(),
                has_bool_taut: false,
            });
            (0, 0, BTreeSet::new(), false, true)
        }
    };

    // Fast-forward untouched declarations `start_idx .. first_diff`.
    if let (Some(st), Some(p)) = (prev_state, plan) {
        for i in start_idx..p.first_diff {
            if control.superseded.load(Relaxed) {
                return Ok(cancelled_pass());
            }
            let root = roots[i];
            let (_, id) = leaf(&work_ast, root);
            let old = &st.roots[i];
            let info = &root_infos[i];
            if info.name == "bool_taut" {
                has_bool_taut = true;
            }
            if skip.contains(&info.token_hash) {
                let _ = recover_failed_root(&mut work_ast, root, &info.scope, id, m, load, &mut broken_names)?;
                continue;
            }
            if can_short_circuit && old.is_theorem && !old.failed && old.slot_delta == 1 {
                let known = old.stmt_known.as_ref().map(|(u, ty)| (*u, ty));
                state(&mut work_ast, id, known);
                work_ast.roots.clear();
                work_ast.roots.push(root);
                let _guard = heather_k1::cancel::scope(control.superseded.clone(), None);
                match attempt_elab(m, load, &mut work_ast, false)? {
                    Ok(_) => continue,
                    Err(e) if e.message == "cancelled" && control.superseded.load(Relaxed) => {
                        return Ok(cancelled_pass());
                    }
                    Err(_) => {
                        // Restore original item if stating failed unexpectedly.
                        work_ast.decls[id.0 as usize] = base_ast.decls[id.0 as usize].clone();
                    }
                }
            }
            work_ast.roots.clear();
            work_ast.roots.push(root);
            let _guard = heather_k1::cancel::scope(control.superseded.clone(), None);
            match attempt_elab(m, load, &mut work_ast, false)? {
                Ok(_) => {}
                Err(e) if e.message == "cancelled" && control.superseded.load(Relaxed) => {
                    return Ok(cancelled_pass());
                }
                Err(_) => {
                    let _ = recover_failed_root(&mut work_ast, root, &info.scope, id, m, load, &mut broken_names)?;
                }
            }
        }
    }

    // Elaborate from `first_diff` onward.
    let mut last_cp_root = if restarted { 0 } else { start_idx };
    for i in first_diff..roots.len() {
        if control.superseded.load(Relaxed) {
            return Ok(cancelled_pass());
        }
        if !uses_grind && i > last_cp_root && (i - last_cp_root) >= CHECKPOINT_STRIDE {
            new_checkpoints.push(Checkpoint {
                root_index: i,
                module: m.copy(),
                loaded_slots: load.slots().to_vec(),
                broken_names: broken_names.clone(),
                has_bool_taut,
            });
            last_cp_root = i;
        }

        let root = roots[i];
        let (_, id) = leaf(&work_ast, root);
        let info = &root_infos[i];
        if info.name == "bool_taut" {
            has_bool_taut = true;
        }
        on_decl(DeclNotice {
            hash: info.token_hash,
            name: &info.name,
            span: info.span,
        });

        let len_before = m.len();
        let loaded_before = load.slots().to_vec();
        let started = Instant::now();
        let mut root_diags: Vec<Diagnostic> = Vec::new();
        let mut failed = false;
        let published_batch: Vec<Checked>;

        if skip.contains(&info.token_hash) {
            failed = true;
            root_diags.push(Diagnostic {
                span: info.span,
                severity: Severity::Error,
                message: format!(
                    "checking `{}` hit the memory or time limit; edit it to try again",
                    info.name
                ),
            });
            published_batch = recover_failed_root(&mut work_ast, root, &info.scope, id, m, load, &mut broken_names)?;
        } else {
            work_ast.roots.clear();
            work_ast.roots.push(root);
            let deadline = control.decl_timeout.map(|d| Instant::now() + d);
            let outcome = {
                let _guard = heather_k1::cancel::scope(control.superseded.clone(), deadline);
                attempt_elab(m, load, &mut work_ast, false)?
            };
            match outcome {
                Ok(batch) => {
                    checked_decls += 1;
                    published_batch = batch;
                }
                Err(mut err) => {
                    if err.message == "cancelled" {
                        if control.superseded.load(Relaxed) {
                            return Ok(cancelled_pass());
                        }
                        failed = true;
                        root_diags.push(Diagnostic {
                            span: info.span,
                            severity: Severity::Error,
                            message: format!(
                                "checking `{}` hit the time limit; edit it to try again",
                                info.name
                            ),
                        });
                        published_batch =
                            recover_failed_root(&mut work_ast, root, &info.scope, id, m, load, &mut broken_names)?;
                    } else {
                        failed = true;
                        if on_demand
                            && !err.is_resource_error()
                            && (err.message == "type mismatch" && err.to_string() == "type mismatch"
                                || err.message == "K1 rejected declaration")
                        {
                            work_ast.roots.clear();
                            work_ast.roots.push(root);
                            let _guard = heather_k1::cancel::scope(control.superseded.clone(), deadline);
                            if let Err(formatted) = attempt_elab(m, load, &mut work_ast, true)? {
                                if formatted.message == "cancelled" && control.superseded.load(Relaxed) {
                                    return Ok(cancelled_pass());
                                }
                                err = formatted;
                            }
                        }
                        let err_span = if err.span.end == 0 { info.span } else { err.span };
                        let err_msg = err.to_string();
                        if let Some(broken) =
                            mentions_broken(source, &work_ast, info.span, err_span, &err_msg, &broken_names)
                        {
                            root_diags.push(Diagnostic {
                                span: err_span,
                                severity: Severity::Hint,
                                message: format!("depends on broken declaration `{broken}`"),
                            });
                        } else {
                            root_diags.push(Diagnostic {
                                span: err_span,
                                severity: Severity::Error,
                                message: err_msg,
                            });
                        }
                        published_batch =
                            recover_failed_root(&mut work_ast, root, &info.scope, id, m, load, &mut broken_names)?;
                    }
                }
            }
        }

        let elapsed = started.elapsed();
        let slot_delta = m.len().saturating_sub(len_before);
        let loaded_changed = load.slots() != loaded_before.as_slice();
        let (stmt_known, stmt_hash) = if info.is_theorem && slot_delta == 1 {
            extract_theorem_statement(m, &published_batch)
        } else {
            (None, None)
        };
        let rel_diags = relativize_diagnostics(&root_diags, info.span.start);
        diagnostics.extend(root_diags);
        cached_roots.push(CachedRoot {
            token_hash: info.token_hash,
            raw_hash: info.raw_hash,
            sig_hash: info.sig_hash,
            is_theorem: info.is_theorem,
            stmt_known,
            stmt_hash,
            failed,
            slot_delta,
            loaded_changed,
            diagnostics: rel_diags,
        });

        if !uses_grind && elapsed >= Duration::from_millis(10) && i + 1 < roots.len() {
            new_checkpoints.push(Checkpoint {
                root_index: i + 1,
                module: m.copy(),
                loaded_slots: load.slots().to_vec(),
                broken_names: broken_names.clone(),
                has_bool_taut,
            });
            last_cp_root = i + 1;
        }

        // Proof-only edit short-circuit: works for both monomorphic and
        // polymorphic `<α>` theorems whenever the elaborated statement
        // `(univ_params, ty)` matches the previous check's statement hash.
        if let (Some(st), Some(p)) = (prev_state, plan)
            && p.proof_only
            && i == p.first_diff
            && slot_delta == 1
            && !loaded_changed
            && stmt_hash.is_some()
            && stmt_hash == st.roots[i].stmt_hash
        {
            for j in (i + 1)..roots.len() {
                let old = &st.roots[j];
                let later = &root_infos[j];
                diagnostics.extend(reanchor_diagnostics(&old.diagnostics, later.span.start));
                if !old.failed {
                    checked_decls += 1;
                }
                cached_roots.push(old.clone());
            }
            return Ok(IncrementalPass {
                diagnostics,
                checked_decls,
                cached_roots,
                new_checkpoints,
                restarted,
                cancelled: false,
            });
        }
    }

    if has_bool_taut {
        let _ = attempt(m, load, |m| m.register_bool_taut().map_err(invalid));
    }

    Ok(IncrementalPass {
        diagnostics,
        checked_decls,
        cached_roots,
        new_checkpoints,
        restarted,
        cancelled: false,
    })
}

fn extract_theorem_statement(m: &Module, batch: &[Checked]) -> (Option<(u16, Expr)>, Option<Hash>) {
    let [Checked::Term(term)] = batch else { return (None, None) };
    let Some(last) = m.len().checked_sub(1) else { return (None, None) };
    let id = last as u32;
    let Ok(ty) = m.arena().decl_type(id) else { return (None, None) };
    let Ok(exported) = m.arena().export(ty) else { return (None, None) };
    let hash = wire::encode(&[Decl::Axiom {
        univ_params: term.univ_params,
        ty: exported.clone(),
    }])
    .ok()
    .map(|bytes| digest(&bytes));
    (Some((term.univ_params, exported)), hash)
}

fn cancelled_pass() -> IncrementalPass {
    IncrementalPass {
        diagnostics: Vec::new(),
        checked_decls: 0,
        cached_roots: Vec::new(),
        new_checkpoints: Vec::new(),
        restarted: false,
        cancelled: true,
    }
}

fn root_unchanged(old: &CachedRoot, new: &RootInfo) -> bool {
    if old.token_hash != new.token_hash {
        return false;
    }
    if !old.diagnostics.is_empty() && old.raw_hash != new.raw_hash {
        return false;
    }
    true
}

fn find_first_diff(old: &[CachedRoot], new: &[RootInfo]) -> usize {
    old.iter()
        .zip(new)
        .take_while(|(o, n)| root_unchanged(o, n))
        .count()
}

fn relativize_diagnostics(diags: &[Diagnostic], root_start: u32) -> Vec<RelativeDiagnostic> {
    diags
        .iter()
        .map(|d| RelativeDiagnostic {
            start_offset: d.span.start.saturating_sub(root_start),
            end_offset: d.span.end.saturating_sub(root_start),
            severity: d.severity,
            message: d.message.clone(),
        })
        .collect()
}

fn reanchor_diagnostics(diags: &[RelativeDiagnostic], root_start: u32) -> Vec<Diagnostic> {
    diags
        .iter()
        .map(|d| Diagnostic {
            span: s::Span {
                start: root_start.saturating_add(d.start_offset),
                end: root_start.saturating_add(d.end_offset),
            },
            severity: d.severity,
            message: d.message.clone(),
        })
        .collect()
}

fn trim_checkpoints(cps: &mut Vec<Checkpoint>) {
    if cps.len() <= MAX_CHECKPOINTS {
        return;
    }
    while cps.len() > MAX_CHECKPOINTS {
        let mid = cps.len() / 2;
        cps.remove(mid);
    }
}

fn compute_root_info(source: &str, ast: &s::Ast<'_>, root: s::DeclId) -> RootInfo {
    let (scope, id) = leaf(ast, root);
    let span = ast[root].span;
    let name = decl_display_name(ast, &scope, id);
    let token_hash = root_hash(source, ast, &scope, span);
    let raw_hash = digest(source[span].as_bytes());
    let (is_theorem, sig_hash) = match &ast[id].kind.item {
        Item::Theorem(_, ty, _) if !ast[id].kind.instance => {
            let sig_span = s::Span {
                start: span.start,
                end: ast[*ty].span.end.max(span.start),
            };
            (true, root_hash(source, ast, &scope, sig_span))
        }
        _ => (false, token_hash),
    };
    RootInfo {
        scope,
        name,
        span,
        token_hash,
        raw_hash,
        sig_hash,
        is_theorem,
    }
}

fn fingerprint_upstream(upstream: &[files::Source]) -> Hash {
    let mut bytes = Vec::new();
    bytes.extend((upstream.len() as u64).to_le_bytes());
    for src in upstream {
        field(&mut bytes, src.name.as_bytes());
        field(&mut bytes, src.text.as_bytes());
    }
    digest(&bytes)
}

/// Run one declaration root, retrying if `load.supply` fills a vacant import.
/// Propagates `Err(io::Error)` only on a restart ("begin again") or `DemandProbe` miss.
fn attempt_elab(
    m: &mut Module,
    load: &mut dyn Load,
    ast: &mut s::Ast<'_>,
    format_on_demand: bool,
) -> Result<std::result::Result<Vec<Checked>, heather_elab_v2_arena::Error>> {
    let (start, reads) = (m.len(), m.registry_reads());
    m.set_format_on_demand(format_on_demand);
    loop {
        let mut batch = Vec::new();
        let result = m.extend_in_place(ast, false, |d| batch.push(d));
        if result.as_ref().is_err_and(|e| e.message == "cancelled") {
            m.set_format_on_demand(false);
            return Ok(Err(result.unwrap_err()));
        }
        let supplied = load.supply(m, m.len() != start);
        match supplied {
            Ok(true) => {
                m.restore_reads(reads.clone());
                continue;
            }
            Ok(false) => {
                m.set_format_on_demand(false);
                return Ok(result.map(|()| batch));
            }
            Err(restart) => {
                m.set_format_on_demand(false);
                return Err(restart);
            }
        }
    }
}

fn recover_failed_root(
    work_ast: &mut s::Ast<'_>,
    root: s::DeclId,
    scope: &str,
    id: s::DeclId,
    m: &mut Module,
    load: &mut dyn Load,
    broken_names: &mut BTreeSet<String>,
) -> Result<Vec<Checked>> {
    if matches!(work_ast[id].kind.item, Item::Theorem(..)) {
        state(work_ast, id, None);
        work_ast.roots.clear();
        work_ast.roots.push(root);
        if let Ok(batch) = attempt_elab(m, load, work_ast, false)? {
            return Ok(batch);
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
    Ok(Vec::new())
}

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

/// Conservatively detect direct imports that contribute no referenced names,
/// operators, instances, tactics, or exports to the current clean file.
fn detect_unused_imports(
    source: &str,
    ast: &s::Ast<'_>,
    pinned: &PinnedUpstream,
    valid_imports: &[String],
    valid_filters: &[Filter],
    valid_spans: &[s::Span],
) -> Vec<(String, s::Span)> {
    let tokens: BTreeSet<&str> = ast.tokens.iter().map(|t| &source[t.span]).collect();
    let syms: BTreeSet<&str> = ast.symbols.iter().copied().collect();
    let uses_tactics = Module::uses_tactics(ast, s::Span { start: 0, end: u32::MAX });
    let uses_loops_or_mut = ["while", "for", "decreases", "mut"].iter().any(|k| tokens.contains(k));
    let uses_arith = ast.exprs.iter().any(|e| {
        matches!(
            e.kind,
            s::Expr::Binary(
                s::Binary::Add
                    | s::Binary::Mul
                    | s::Binary::Sub
                    | s::Binary::Div
                    | s::Binary::Rem
                    | s::Binary::Lt
                    | s::Binary::Le
                    | s::Binary::Gt
                    | s::Binary::Ge,
                ..
            )
        )
    });
    let mut path_strings: BTreeSet<String> = BTreeSet::new();
    for expr in &ast.exprs {
        if let s::Expr::Path(parts) = &expr.kind && parts.len() > 1 {
            path_strings.insert(parts.iter().map(|n| ast[n.kind]).collect::<Vec<_>>().join("::"));
        }
    }

    let mut unused = Vec::new();
    for ((dep, filter), &span) in valid_imports.iter().zip(valid_filters).zip(valid_spans) {
        if filter.export {
            continue;
        }
        let Some(seg) = pinned.build.modules.get(dep.as_str()) else { continue };
        // Check if any public symbol exported by `dep` (or its transitive chain) is mentioned.
        let mut used = false;
        for sym in &seg.slots {
            if seg.hidden.contains(sym) || sym.name.starts_with(['#', '$']) {
                continue;
            }
            if let Some(sel) = &filter.selection && !sel.contains(&sym.name) {
                continue;
            }
            let short = sym.name.rsplit("::").next().unwrap_or(&sym.name);
            if syms.contains(short)
                || syms.contains(sym.name.as_str())
                || path_strings.contains(&sym.name)
                || path_strings.contains(&format!("{}::{}", sym.module, sym.name))
            {
                used = true;
                break;
            }
        }
        if used {
            continue;
        }
        // Check registries (operators, instances, tactics, omega/grind rules) in `dep` and its deps.
        for mod_name in std::iter::once(dep).chain(seg.dependencies.iter()) {
            let Some(mseg) = pinned.build.modules.get(mod_name.as_str()) else { continue };
            let delta = &mseg.registry_delta;
            if delta.designations.iter().any(|d| tokens.contains(d.op.as_str())) {
                used = true;
                break;
            }
            if !delta.instances.is_empty() && (uses_arith || uses_tactics || uses_loops_or_mut) {
                used = true;
                break;
            }
            if !delta.entries.is_empty() && uses_tactics {
                used = true;
                break;
            }
            if uses_loops_or_mut && (mod_name.ends_with("::loop") || mod_name.ends_with("::condition")) {
                used = true;
                break;
            }
        }
        if !used {
            unused.push((dep.clone(), span));
        }
    }
    unused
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
