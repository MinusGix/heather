//! Demand-first `DeclRecordCache` replay for `heather-lsp` (Wave H2).
//!
//! When an open buffer's upstream import closure already has verified clean
//! stamps on disk (`.hmi` or `clean-*.hsc`, acyclic or cyclic) and none of its
//! upstream modules have unsaved in-memory edits, LSP replays only the upstream
//! declarations demanded by the buffer from `DeclRecordCache` (read-only,
//! vouched by the verdict store) and then elaborates the buffer itself fresh
//! with `check_module_source` so diagnostics, info-tree hover, `heather/goal`,
//! `import_hover`, `Lint::UnusedImport` / `LintFix` code actions, and
//! `MemberCatalog` completions stay identical to cold checking.

use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use heather_cache::decl_cache::{
    DeclRecordCache, DemandDeclProvider, LoadedSccBundle,
};
use heather_cache::module_image::ImageFreshness;
use heather_cli::loader;
use heather_cli::semantic::{
    CyclicDemandReplayPlan, plan_cyclic_demand_replay, probe_clean_closure,
};
use heather_elab::decl_record::{CyclicElabOutcome, DeclRecord, DeclReplayProvider};
use heather_elab::gate::KernelGate;
use heather_elab::{
    ElabError, Elaborator, Interrupt, LintProfile, Span, canonical_module_name,
    resolve_relative_module_name, source_identifiers,
};
use heather_syntax::{DatareprBody, File, Item, leading_imports, parse_file};

use crate::completions::MemberCatalog;

/// Candidate on-disk cache directories in priority order, filtered to existing
/// directories that actually contain a `decl-records` or `modules-v1` store.
pub(crate) fn resolve_cache_dirs(root: Option<&Path>) -> Vec<PathBuf> {
    let mut raw = Vec::new();
    if let Some(env_dir) = std::env::var_os(heather_cache::CACHE_DIR_ENV)
        .filter(|d| !d.is_empty())
        .map(PathBuf::from)
    {
        // `heather check --cache` with `HEATHER_CACHE_DIR` writes to `$HEATHER_CACHE_DIR/check`.
        raw.push(env_dir.join("check"));
        // Direct `--cache-dir` / `DeclRecordCache::new(&dir)` layouts live directly under `dir`.
        raw.push(env_dir.clone());
        // Shared workspace test/CLI image store (`$HEATHER_CACHE_DIR/cli-check-images`).
        raw.push(env_dir.join(heather_cache::CLI_CHECK_IMAGES));
    } else {
        if let Some(root) = root {
            raw.push(root.join(heather_cache::DEFAULT_DIR));
            raw.push(root.join(".heather-cache"));
            raw.push(root.join("target").join(heather_cache::CLI_CHECK_IMAGES));
        }
        raw.push(heather_cache::default_dir());
    }

    let mut out = Vec::new();
    for dir in raw {
        if (dir.join("decl-records").is_dir() || dir.join("modules-v1").is_dir())
            && !out.contains(&dir)
        {
            out.push(dir);
        }
    }
    out
}

/// Read-only handle to the on-disk kernel verdict store (`entries-v1.tsv` +
/// journal), kept open across checks so replayed `DeclRecord` bindings are
/// vouched without re-reading the base file or ever writing to disk.
#[derive(Default)]
pub(crate) struct VerdictStorePool {
    loaded: Option<(PathBuf, Arc<heather_cache::Cache>)>,
}

impl VerdictStorePool {
    pub(crate) fn fork_for(&mut self, cache_dir: &Path) -> Arc<dyn KernelGate> {
        if let Some((dir, cache)) = &self.loaded
            && dir == cache_dir
        {
            cache.refresh_journal();
            return Arc::new(cache.fork());
        }
        let (cache, _rejected) = heather_cache::Cache::open(cache_dir.to_path_buf());
        let shared = Arc::new(cache);
        let fork = Arc::new(shared.fork());
        self.loaded = Some((cache_dir.to_path_buf(), shared));
        fork
    }
}

/// Warm in-memory demand-first upstream prefix: contains all upstream module
/// scopes plus the subset of upstream declarations demanded by the buffer.
pub(crate) struct DemandPrefix {
    pub(crate) package: String,
    pub(crate) upstream_key: Vec<(String, String)>,
    pub(crate) cache_dir: PathBuf,
    pub(crate) base_elab: Elaborator,
    pub(crate) catalog: MemberCatalog,
    pub(crate) demanded_idents: BTreeSet<String>,
    pub(crate) upstream_declared_names: BTreeSet<String>,
    pub(crate) listed_imports_covered: BTreeSet<(String, String)>,
}

pub(crate) enum DemandReuseResult {
    Hit {
        elab: Elaborator,
        errors: Vec<ElabError>,
    },
    Interrupted,
    Miss,
}

impl DemandPrefix {
    /// Attempt to re-check `target` on a clone of `self.base_elab` without
    /// touching `DeclRecordCache` on disk. Reuses only when no new upstream
    /// identifiers or uncovered listed imports were introduced and all errors
    /// (if any) are definitely target-local.
    pub(crate) fn try_reuse(
        &self,
        current_package: &str,
        upstream_key: &[(String, String)],
        cache_dir: &Path,
        target_name: &str,
        target_src: &str,
        target_file: &File,
        target_profile: LintProfile,
        verdict_gate: Arc<dyn KernelGate>,
        interrupt: Interrupt,
    ) -> DemandReuseResult {
        if self.package != current_package
            || self.upstream_key.as_slice() != upstream_key
            || self.cache_dir != cache_dir
            || !target_eligible_for_demand(target_file)
        {
            return DemandReuseResult::Miss;
        }
        let canon_target = canonical_module_name(target_name);
        let needed_listed = collect_target_listed_imports(&canon_target, target_src);
        if !needed_listed.is_subset(&self.listed_imports_covered) {
            return DemandReuseResult::Miss;
        }
        let target_idents = source_identifiers(target_src);
        for ident in &target_idents {
            if self.upstream_declared_names.contains(ident) && !self.demanded_idents.contains(ident)
            {
                return DemandReuseResult::Miss;
            }
        }
        let mut elab = self.base_elab.clone();
        elab.set_gate(verdict_gate);
        elab.set_interrupt(Some(interrupt));
        elab.set_lint_profile(target_profile);
        elab.set_info_tree(true);
        let errors = elab.check_module_source(target_name, target_src);
        if elab.interrupted() {
            return DemandReuseResult::Interrupted;
        }
        if errors.is_empty()
            || errors
                .iter()
                .all(|e| is_definitely_target_local_error(e, &self.upstream_declared_names))
        {
            DemandReuseResult::Hit { elab, errors }
        } else {
            DemandReuseResult::Miss
        }
    }
}

/// Pick the best candidate cache directory for an acyclic closure where every
/// upstream module (`i != target_idx`) holds a verified clean `.hmi` or
/// `clean-*.hsc` stamp, preferring a directory that has per-module
/// `DeclRecordCache` bundles for at least one upstream module.
pub(crate) fn select_cache_dir_acyclic(
    candidates: &[PathBuf],
    modules: &[loader::Module],
    lint_profiles: &[LintProfile],
    target_idx: usize,
) -> Option<PathBuf> {
    if modules.len() <= 1 {
        return None;
    }
    let mut fallback: Option<PathBuf> = None;
    for dir in candidates {
        let probe = probe_clean_closure(dir, ImageFreshness::Exact, modules, lint_profiles);
        let all_upstream_clean = (0..modules.len())
            .filter(|&i| i != target_idx)
            .all(|i| probe[i].is_some());
        if !all_upstream_clean {
            continue;
        }
        let dcache = DeclRecordCache::new(dir);
        let has_records = (0..modules.len())
            .filter(|&i| i != target_idx)
            .any(|i| dcache.has_module_records(&modules[i].name, ImageFreshness::Exact));
        if has_records {
            return Some(dir.clone());
        }
        if fallback.is_none() {
            fallback = Some(dir.clone());
        }
    }
    fallback
}

/// Pick the best candidate cache directory for a cyclic closure whose target
/// sits in its own singleton SCC and whose upstream SCCs all hold verified
/// clean stamps.
pub(crate) fn select_cache_dir_cyclic(
    candidates: &[PathBuf],
    cyclic: &loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    target_idx: usize,
) -> Option<(PathBuf, CyclicDemandReplayPlan)> {
    let mut fallback: Option<(PathBuf, CyclicDemandReplayPlan)> = None;
    for dir in candidates {
        let Some(plan) = plan_cyclic_demand_replay(
            dir,
            ImageFreshness::Exact,
            cyclic,
            lint_profiles,
            &[target_idx],
            false,
            false,
        ) else {
            continue;
        };
        let dcache = DeclRecordCache::new(dir);
        let has_records = (0..cyclic.graph.modules.len())
            .filter(|&i| i != target_idx)
            .any(|i| dcache.has_module_records(&cyclic.graph.modules[i].name, ImageFreshness::Exact));
        if has_records {
            return Some((dir.clone(), plan));
        }
        if fallback.is_none() {
            fallback = Some((dir.clone(), plan));
        }
    }
    fallback
}

pub(crate) enum DemandRunResult {
    Checked {
        elab: Elaborator,
        errors: Vec<ElabError>,
        prefix: DemandPrefix,
        #[allow(dead_code)]
        replayed_upstream_items: usize,
    },
    Interrupted,
    FallbackToFull,
}

/// Thin wrapper around [`DemandDeclProvider`] that records which upstream
/// `(canonical_module, span_start, item_name)` records were replayed from `DeclRecordCache`.
struct RecordingDeclProvider<'a> {
    inner: DemandDeclProvider<'a>,
    replayed: Vec<(String, usize, String)>,
}

impl<'a> RecordingDeclProvider<'a> {
    fn new(inner: DemandDeclProvider<'a>) -> Self {
        Self { inner, replayed: Vec::new() }
    }
}

impl DeclReplayProvider for RecordingDeclProvider<'_> {
    fn lookup(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        self.lookup_with_hints(elab, module, source_slice, &mut Vec::new())
    }

    fn lookup_with_hints(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
        missing: &mut Vec<String>,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        let (rec, dep_map) = self.inner.lookup_with_hints(elab, module, source_slice, missing)?;
        self.replayed.push((rec.module.clone(), rec.span_start, rec.item_name.clone()));
        Some((rec, dep_map))
    }
}

/// Run demand-first `DeclRecordCache` replay over `ordered_upstream`, build a
/// clean pre-target `base_elab`, and elaborate `target` fresh via
/// `check_module_source` with `info_tree(true)` so diagnostics, hover, goals,
/// import explanations, and `LintFix` code actions are preserved identically.
#[allow(clippy::too_many_arguments)]
pub(crate) fn run_demand_upstream_check(
    cache_dir: &Path,
    verdict_gate: Arc<dyn KernelGate>,
    ordered_upstream: &[(&loader::Module, LintProfile)],
    target: (&loader::Module, LintProfile),
    target_file: &File,
    current_package: &str,
    import_members: MemberCatalog,
    interrupt: Interrupt,
) -> Result<DemandRunResult, ElabError> {
    if ordered_upstream.is_empty() || !target_eligible_for_demand(target_file) {
        return Ok(DemandRunResult::FallbackToFull);
    }

    let (target_mod, target_profile) = target;
    let canon_target = canonical_module_name(&target_mod.name);
    let target_ord = ordered_upstream.len();

    let dcache = DeclRecordCache::new(cache_dir);
    let mut all_specs: Vec<(&str, &str, LintProfile)> =
        Vec::with_capacity(ordered_upstream.len() + 1);
    for &(m, profile) in ordered_upstream {
        all_specs.push((m.name.as_str(), m.src.as_str(), profile));
    }
    all_specs.push((target_mod.name.as_str(), target_mod.src.as_str(), target_profile));

    let mut probe_elab = Elaborator::with_prelude()?;
    probe_elab.set_kernel_workers(1);
    probe_elab.set_gate(Arc::clone(&verdict_gate));
    probe_elab.set_interrupt(Some(interrupt.clone()));
    probe_elab.set_info_tree(false);

    let fresh = [canon_target.as_str()];
    let inner = DemandDeclProvider::new(&dcache, ImageFreshness::Exact, &fresh, None);
    let mut prov = RecordingDeclProvider::new(inner);
    let probe_res = probe_elab.elab_modules_on_demand(&all_specs, &[target_ord], Some(&mut prov), true);
    let recorded_replays = prov.replayed;

    if probe_elab.interrupted() {
        return Ok(DemandRunResult::Interrupted);
    }

    let parsed_upstream: Vec<Option<File>> =
        ordered_upstream.iter().map(|(m, _)| parse_file(&m.src).ok()).collect();
    let upstream_declared_names = collect_upstream_declared_names(&parsed_upstream);
    let listed_imports = collect_target_listed_imports(&canon_target, &target_mod.src);
    let upstream_key: Vec<(String, String)> = ordered_upstream
        .iter()
        .map(|(m, _)| (m.name.clone(), m.src.clone()))
        .collect();

    let upstream_specs: Vec<(&str, &str, LintProfile)> = ordered_upstream
        .iter()
        .map(|&(m, profile)| (m.name.as_str(), m.src.as_str(), profile))
        .collect();

    match probe_res {
        Ok(outcome) => {
            let replayed_upstream_items = recorded_replays.len();
            // Check whether every listed import in `target` (`import m::{a, b};`)
            // was already committed by `outcome.records`. Unused listed imports
            // must still be declared in `base_elab` so `enter_module` succeeds
            // and `finalize_module_imports` emits `Lint::UnusedImport` + `LintFix`.
            let committed_items: BTreeSet<(usize, usize)> = items_from_records(
                ordered_upstream,
                &parsed_upstream,
                outcome
                    .records
                    .iter()
                    .filter(|r| r.module != canon_target)
                    .map(|r| (r.module.as_str(), r.span_start, r.item_name.as_str())),
            )
            .into_iter()
            .collect();
            let listed_items =
                items_for_listed_imports(ordered_upstream, &parsed_upstream, &listed_imports);
            let needs_extra_listed = listed_items.iter().any(|it| !committed_items.contains(it));

            let base_opt = if !needs_extra_listed {
                replay_upstream_only(&outcome, &canon_target, Arc::clone(&verdict_gate))
            } else {
                let mut required: Vec<(usize, usize)> = committed_items.into_iter().collect();
                required.extend(listed_items);
                required.sort_unstable();
                required.dedup();
                match build_upstream_by_items(
                    &upstream_specs,
                    &required,
                    prov.inner,
                    Arc::clone(&verdict_gate),
                    interrupt.clone(),
                )? {
                    UpstreamItemsBuild::Ok(elab) => Some(elab),
                    UpstreamItemsBuild::Interrupted => return Ok(DemandRunResult::Interrupted),
                    UpstreamItemsBuild::Failed => None,
                }
            };
            let Some(mut base_elab) = base_opt else {
                return Ok(DemandRunResult::FallbackToFull);
            };

            let mut check_elab = base_elab.clone();
            check_elab.set_gate(verdict_gate);
            check_elab.set_interrupt(Some(interrupt));
            check_elab.set_lint_profile(target_profile);
            check_elab.set_info_tree(true);
            let errors = check_elab.check_module_source(&target_mod.name, &target_mod.src);
            if check_elab.interrupted() {
                return Ok(DemandRunResult::Interrupted);
            }
            // `probe_elab` succeeded with zero errors; if `check_elab` disagrees,
            // fall back cleanly to full topological/SCC elaboration.
            if !errors.is_empty() {
                return Ok(DemandRunResult::FallbackToFull);
            }

            base_elab.set_interrupt(None);
            let prefix = DemandPrefix {
                package: current_package.to_string(),
                upstream_key,
                cache_dir: cache_dir.to_path_buf(),
                base_elab,
                catalog: import_members,
                demanded_idents: source_identifiers(&target_mod.src),
                upstream_declared_names,
                listed_imports_covered: listed_imports,
            };
            Ok(DemandRunResult::Checked {
                elab: check_elab,
                errors,
                prefix,
                replayed_upstream_items,
            })
        }
        Err((fail_pos, probe_err)) => {
            // An upstream failure in demand order (all upstream stamps were
            // clean) indicates a demand-order limitation; fall back cleanly.
            if fail_pos < target_ord {
                return Ok(DemandRunResult::FallbackToFull);
            }
            let replayed_upstream_items = recorded_replays.len();
            let target_idents = source_identifiers(&target_mod.src);
            let mut required = items_from_records(
                ordered_upstream,
                &parsed_upstream,
                recorded_replays
                    .iter()
                    .map(|(m, span_start, n)| (m.as_str(), *span_start, n.as_str())),
            );
            required.extend(items_from_static_scan(
                ordered_upstream,
                &parsed_upstream,
                &target_idents,
                &target_mod.src,
            ));
            required.extend(items_for_listed_imports(
                ordered_upstream,
                &parsed_upstream,
                &listed_imports,
            ));
            required.sort_unstable();
            required.dedup();

            let mut base_elab = match build_upstream_by_items(
                &upstream_specs,
                &required,
                prov.inner,
                Arc::clone(&verdict_gate),
                interrupt.clone(),
            )? {
                UpstreamItemsBuild::Ok(elab) => elab,
                UpstreamItemsBuild::Interrupted => return Ok(DemandRunResult::Interrupted),
                UpstreamItemsBuild::Failed => return Ok(DemandRunResult::FallbackToFull),
            };

            let mut check_elab = base_elab.clone();
            check_elab.set_gate(verdict_gate);
            check_elab.set_interrupt(Some(interrupt));
            check_elab.set_lint_profile(target_profile);
            check_elab.set_info_tree(true);
            let errors = check_elab.check_module_source(&target_mod.name, &target_mod.src);
            if check_elab.interrupted() {
                return Ok(DemandRunResult::Interrupted);
            }
            if errors.is_empty() {
                return Ok(DemandRunResult::FallbackToFull);
            }
            let all_sound = errors.iter().all(|e| {
                same_error_site(e, &probe_err)
                    || is_definitely_target_local_error(e, &upstream_declared_names)
            });
            if !all_sound {
                return Ok(DemandRunResult::FallbackToFull);
            }

            base_elab.set_interrupt(None);
            let prefix = DemandPrefix {
                package: current_package.to_string(),
                upstream_key,
                cache_dir: cache_dir.to_path_buf(),
                base_elab,
                catalog: import_members,
                demanded_idents: target_idents,
                upstream_declared_names,
                listed_imports_covered: listed_imports,
            };
            Ok(DemandRunResult::Checked {
                elab: check_elab,
                errors,
                prefix,
                replayed_upstream_items,
            })
        }
    }
}

/// Load cached `DeclRecordCache` bundles for clean non-target partners inside a
/// multi-module cyclic SCC so the target module always elaborates fresh while
/// its clean cyclic partners can still replay cached declarations.
pub(crate) fn load_cyclic_partner_bundles(
    cache_dir: &Path,
    partner_modules: &[&str],
) -> Vec<LoadedSccBundle> {
    let dcache = DeclRecordCache::new(cache_dir);
    partner_modules
        .iter()
        .filter_map(|name| dcache.load_module_records(name, ImageFreshness::Exact))
        .collect()
}

fn target_eligible_for_demand(file: &File) -> bool {
    !file.items.iter().any(|item| {
        matches!(item, Item::Generate(_))
            || matches!(item, Item::Import(imp) if imp.whole)
    })
}

fn replay_upstream_only(
    outcome: &CyclicElabOutcome,
    canon_target: &str,
    verdict_gate: Arc<dyn KernelGate>,
) -> Option<Elaborator> {
    let mut base = Elaborator::with_prelude().ok()?;
    base.set_kernel_workers(1);
    base.set_gate(verdict_gate);
    let prelude_len = base.psi().bindings.len();

    let up_scopes: Vec<_> = outcome
        .scopes
        .iter()
        .filter(|s| s.module != canon_target)
        .cloned()
        .collect();
    let up_records: Vec<_> = outcome
        .records
        .iter()
        .filter(|r| r.module != canon_target)
        .cloned()
        .collect();
    let up_reexports: Vec<(String, String, String)> = outcome
        .reexport_aliases
        .iter()
        .filter(|(facade, origin, _)| facade != canon_target && origin != canon_target)
        .cloned()
        .collect();

    let mut old_to_new: HashMap<usize, usize> = HashMap::new();
    let mut cursor = prelude_len;
    for rec in &up_records {
        for j in 0..rec.extension.len() {
            old_to_new.insert(rec.base_psi_len + j, cursor + j);
        }
        cursor += rec.extension.len();
    }

    base.replay_scc_records(&up_scopes, &up_records, &up_reexports, |_rec_idx, old_abs, _| {
        if old_abs < prelude_len {
            Some(old_abs)
        } else {
            old_to_new.get(&old_abs).copied()
        }
    })
    .ok()?;
    Some(base)
}

enum UpstreamItemsBuild {
    Ok(Elaborator),
    Interrupted,
    Failed,
}

fn build_upstream_by_items(
    upstream_specs: &[(&str, &str, LintProfile)],
    required_items: &[(usize, usize)],
    provider: DemandDeclProvider<'_>,
    verdict_gate: Arc<dyn KernelGate>,
    interrupt: Interrupt,
) -> Result<UpstreamItemsBuild, ElabError> {
    let mut elab = Elaborator::with_prelude()?;
    elab.set_kernel_workers(1);
    elab.set_gate(verdict_gate);
    elab.set_interrupt(Some(interrupt));
    elab.set_info_tree(false);

    let mut provider = provider.for_new_elaborator();
    let res = elab.elab_items_on_demand(upstream_specs, required_items, Some(&mut provider), false);
    if elab.interrupted() {
        return Ok(UpstreamItemsBuild::Interrupted);
    }
    match res {
        Ok(_) => Ok(UpstreamItemsBuild::Ok(elab)),
        Err(_) => Ok(UpstreamItemsBuild::Failed),
    }
}

fn collect_target_listed_imports(canon_target: &str, src: &str) -> BTreeSet<(String, String)> {
    let mut out = BTreeSet::new();
    for imp in leading_imports(src) {
        if imp.tactic || imp.listed.is_empty() {
            continue;
        }
        let Ok(imp_mod) = resolve_relative_module_name(canon_target, &imp.module) else {
            continue;
        };
        for (name, _) in imp.listed {
            out.insert((imp_mod.clone(), name));
        }
    }
    out
}

fn collect_upstream_declared_names(parsed: &[Option<File>]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for file in parsed.iter().flatten() {
        for item in &file.items {
            collect_item_declared_names(item, &mut out);
        }
    }
    out
}

fn collect_item_declared_names(item: &Item, out: &mut BTreeSet<String>) {
    match item {
        Item::Decl(d) => insert_decl_names(&d.name, out),
        Item::Prefixed(p) => insert_decl_names(&p.decl.name, out),
        Item::Inductive(ind) => insert_inductive_names(ind, out),
        Item::PrefixedRecord(p) => insert_inductive_names(&p.record, out),
        Item::Class(cls) => {
            out.insert(cls.name.clone());
            for f in &cls.fields {
                if let Some(name) = &f.name {
                    out.insert(name.clone());
                }
            }
        }
        Item::Datarepr(dr) => {
            out.insert(dr.name.clone());
            if let DatareprBody::Fields(fields) = &dr.body {
                for f in fields {
                    out.insert(f.name.clone());
                }
            }
        }
        _ => {}
    }
}

fn insert_decl_names(name: &str, out: &mut BTreeSet<String>) {
    out.insert(name.to_string());
    if let Some((owner, member)) = name.split_once("::") {
        out.insert(owner.to_string());
        out.insert(member.to_string());
    }
}

fn insert_inductive_names(ind: &heather_syntax::InductiveDecl, out: &mut BTreeSet<String>) {
    out.insert(ind.name.clone());
    for ctor in &ind.ctors {
        out.insert(ctor.name.clone());
        for f in &ctor.fields {
            if let Some(name) = &f.name {
                out.insert(name.clone());
            }
        }
    }
}

fn item_matches_name(item: &Item, target_name: &str) -> bool {
    let mut names = BTreeSet::new();
    collect_item_declared_names(item, &mut names);
    names.contains(target_name)
}

fn item_span_start(item: &Item) -> usize {
    match item {
        Item::Decl(d) => d.span.start,
        Item::Inductive(i) => i.span.start,
        Item::Class(c) => c.span.start,
        Item::Instance(i) => i.span.start,
        Item::Designation(d) => d.span.start,
        Item::Datarepr(d) => d.span.start,
        Item::Impl(i) => i.span.start,
        Item::Import(i) => i.span.start,
        Item::UseInstance(u) => u.span.start,
        Item::Generate(g) => g.span.start,
        Item::Prefixed(p) => p.span.start,
        Item::PrefixedRecord(p) => p.span.start,
    }
}

fn item_matches_record(item: &Item, span_start: usize, record_name: &str) -> bool {
    if item_span_start(item) == span_start {
        return true;
    }
    let normalized = record_name
        .strip_prefix("class ")
        .or_else(|| record_name.strip_prefix("datarepr "))
        .or_else(|| record_name.strip_prefix("record "))
        .unwrap_or(record_name);
    item_matches_name(item, normalized)
}

fn items_from_records<'a>(
    ordered_upstream: &[(&loader::Module, LintProfile)],
    parsed: &[Option<File>],
    records: impl Iterator<Item = (&'a str, usize, &'a str)>,
) -> Vec<(usize, usize)> {
    let mut mod_idx_by_canon: BTreeMap<String, usize> = BTreeMap::new();
    for (i, (m, _)) in ordered_upstream.iter().enumerate() {
        mod_idx_by_canon.insert(canonical_module_name(&m.name), i);
    }
    let mut out = Vec::new();
    for (canon_mod, span_start, item_name) in records {
        let Some(&mod_idx) = mod_idx_by_canon.get(canon_mod) else { continue };
        let Some(file) = parsed[mod_idx].as_ref() else { continue };
        for (item_idx, item) in file.items.iter().enumerate() {
            if item_matches_record(item, span_start, item_name) {
                out.push((mod_idx, item_idx));
            }
        }
    }
    out
}

fn items_for_listed_imports(
    ordered_upstream: &[(&loader::Module, LintProfile)],
    parsed: &[Option<File>],
    listed: &BTreeSet<(String, String)>,
) -> Vec<(usize, usize)> {
    if listed.is_empty() {
        return Vec::new();
    }
    let mut mod_idx_by_canon: BTreeMap<String, usize> = BTreeMap::new();
    for (i, (m, _)) in ordered_upstream.iter().enumerate() {
        mod_idx_by_canon.insert(canonical_module_name(&m.name), i);
    }
    let mut out = Vec::new();
    for (imp_mod, name) in listed {
        // First check the directly imported module.
        let mut found = false;
        if let Some(&mod_idx) = mod_idx_by_canon.get(imp_mod)
            && let Some(file) = parsed[mod_idx].as_ref()
        {
            for (item_idx, item) in file.items.iter().enumerate() {
                if item_matches_name(item, name) {
                    out.push((mod_idx, item_idx));
                    found = true;
                }
            }
        }
        // If `imp_mod` re-exports `name` from an earlier upstream module, match it there too.
        if !found {
            for (mod_idx, file) in parsed.iter().enumerate() {
                let Some(file) = file.as_ref() else { continue };
                for (item_idx, item) in file.items.iter().enumerate() {
                    if item_matches_name(item, name) {
                        out.push((mod_idx, item_idx));
                    }
                }
            }
        }
    }
    out
}

fn items_from_static_scan(
    ordered_upstream: &[(&loader::Module, LintProfile)],
    parsed: &[Option<File>],
    target_idents: &BTreeSet<String>,
    target_src: &str,
) -> Vec<(usize, usize)> {
    let mut out = Vec::new();
    for (mod_idx, ((m, _), file)) in ordered_upstream.iter().zip(parsed).enumerate() {
        let Some(file) = file.as_ref() else { continue };
        for (item_idx, item) in file.items.iter().enumerate() {
            let matched = match item {
                Item::Import(_) => false,
                Item::Designation(des) => target_src.contains(&des.symbol),
                Item::Instance(inst) => {
                    let cls_leaf = inst.class.name.rsplit("::").next().unwrap_or(&inst.class.name);
                    target_idents.contains(cls_leaf)
                        || m.src
                            .get(inst.span.start..inst.span.end.min(m.src.len()))
                            .is_some_and(|snippet| {
                                source_identifiers(snippet)
                                    .iter()
                                    .any(|id| target_idents.contains(id))
                            })
                }
                Item::UseInstance(ui) => {
                    let leaf = ui.target.rsplit("::").next().unwrap_or(&ui.target);
                    target_idents.contains(leaf)
                }
                Item::Impl(imp) => {
                    let op_leaf = imp.op.rsplit("::").next().unwrap_or(&imp.op);
                    let repr_leaf = imp.repr.rsplit("::").next().unwrap_or(&imp.repr);
                    target_idents.contains(op_leaf) || target_idents.contains(repr_leaf)
                }
                _ => {
                    let mut names = BTreeSet::new();
                    collect_item_declared_names(item, &mut names);
                    names.iter().any(|n| target_idents.contains(n))
                }
            };
            if matched {
                out.push((mod_idx, item_idx));
            }
        }
    }
    out
}

fn error_span_of(error: &ElabError) -> Span {
    match error {
        ElabError::Parse(error) => error.span,
        ElabError::Elab { span, .. }
        | ElabError::Kernel { span, .. }
        | ElabError::Resolution { span, .. }
        | ElabError::ArgSlotEscape { span } => *span,
        ElabError::UnsolvedGoals { goals, .. } => {
            goals.first().map(|goal| goal.span).unwrap_or(Span { start: 0, end: 0 })
        }
    }
}

fn same_error_site(a: &ElabError, b: &ElabError) -> bool {
    a.code() == b.code() && error_span_of(a) == error_span_of(b)
}

fn is_definitely_target_local_error(
    error: &ElabError,
    upstream_declared_names: &BTreeSet<String>,
) -> bool {
    match error {
        ElabError::Parse(_) | ElabError::UnsolvedGoals { .. } => true,
        ElabError::Elab { msg, .. } if error.code() == "resolve/unbound" => {
            extract_unbound_ident(msg)
                .is_some_and(|ident| !upstream_declared_names.contains(ident))
        }
        _ => false,
    }
}

fn extract_unbound_ident(msg: &str) -> Option<&str> {
    for prefix in ["unbound name `", "unknown type `"] {
        if let Some(rest) = msg.strip_prefix(prefix) {
            let end = rest.find('`')?;
            let raw = &rest[..end];
            return Some(raw.rsplit("::").next().unwrap_or(raw));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use heather_cache::decl_cache::PsiHashIndex;
    use heather_cache::module_image::ModuleCacheKey;
    use heather_elab::ModuleDependencyIdentity;

    fn temp_dir(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "heather-lsp-demand-{tag}-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn demand_replay_replays_only_demanded_upstream_decl_and_preserves_lsp_metadata() {
        let dir = temp_dir("unit-acyclic");
        let cache_dir = dir.join("cache");
        let used_src = "fn used_fn() -> Nat { 7 }\nfn untouched_fn() -> Nat { 99 }\n";
        let unused_src = "fn dead_fn() -> Nat { 42 }\n";
        let main_src = "\
import used_mod;
import unused_mod;

fn answer() -> Nat { used_fn() }
";
        std::fs::write(dir.join("used_mod.hthr"), used_src).unwrap();
        std::fs::write(dir.join("unused_mod.hthr"), unused_src).unwrap();
        std::fs::write(dir.join("main.hthr"), main_src).unwrap();

        // Warm DeclRecordCache with both upstream modules.
        let dcache = DeclRecordCache::new(&cache_dir);
        let mut warm = Elaborator::with_prelude().unwrap();
        warm.set_kernel_workers(1);
        let mut psi_idx = PsiHashIndex::new();
        for (name, src) in [("used_mod", used_src), ("unused_mod", unused_src)] {
            let outcome = warm
                .elab_cyclic_modules_cached(&[(name, src, LintProfile::Default)], None, true)
                .expect("warm upstream");
            dcache
                .save_module_records(&outcome, &[name], &warm, &mut psi_idx)
                .unwrap();
            let key = ModuleCacheKey::for_source(
                name,
                src,
                &ModuleDependencyIdentity::new(Vec::new()),
                LintProfile::Default,
            );
            let iface = DeclRecordCache::clean_stamp_interface(key);
            dcache.save_clean_module_stamp(key, iface).unwrap();
        }

        let modules = loader::load_overlay(
            &dir.join("main.hthr"),
            std::slice::from_ref(&dir),
            main_src,
        )
        .map_err(|e| e.msg)
        .unwrap();
        let target_idx = modules.len() - 1;
        let profiles = vec![LintProfile::Default; modules.len()];

        let selected = select_cache_dir_acyclic(
            std::slice::from_ref(&cache_dir),
            &modules,
            &profiles,
            target_idx,
        );
        assert_eq!(selected.as_deref(), Some(cache_dir.as_path()));

        let upstream: Vec<(&loader::Module, LintProfile)> = modules[..target_idx]
            .iter()
            .map(|m| (m, LintProfile::Default))
            .collect();
        let import_pairs: Vec<(String, String)> = upstream
            .iter()
            .map(|(m, _)| (m.name.clone(), m.src.clone()))
            .collect();
        let import_members = MemberCatalog::for_imports(&import_pairs, "main");
        let target_file = parse_file(main_src).unwrap();
        let mut pool = VerdictStorePool::default();
        let gate = pool.fork_for(&cache_dir);
        let interrupt: Interrupt = std::rc::Rc::new(|| false);

        use heather_elab::stats::{self, Counter, ScopeKind};
        stats::enable();
        let run = stats::scope(ScopeKind::Run, "", "");
        let res = run_demand_upstream_check(
            &cache_dir,
            gate,
            &upstream,
            (&modules[target_idx], LintProfile::Default),
            &target_file,
            "main",
            import_members,
            interrupt.clone(),
        )
        .unwrap();

        drop(run);
        let rows = stats::take_rows();
        stats::disable();
        let run = rows.iter().find(|r| r.kind == ScopeKind::Run).unwrap();
        assert_eq!(run.counters[Counter::DeclBundlesDecoded as usize], 1);
        assert_eq!(run.counters[Counter::DeclRecordsDecoded as usize], 1);

        let DemandRunResult::Checked { mut elab, errors, prefix, replayed_upstream_items } = res
        else {
            panic!("expected demand-first check to succeed");
        };
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
        // Only `used_fn` should have been replayed from `DeclRecordCache` (`untouched_fn`
        // and `dead_fn` were never demanded!).
        assert_eq!(replayed_upstream_items, 1);

        // Info tree, unused-import LintFix warning, and import explanation are all intact.
        let info = elab.take_info();
        assert!(!info.is_empty(), "expected non-empty info tree");
        let warnings = elab.take_warnings();
        assert_eq!(warnings.len(), 1, "expected 1 unused-import warning: {warnings:?}");
        assert_eq!(warnings[0].lint, heather_elab::Lint::UnusedImport);
        assert!(warnings[0].fix.is_some());
        let explanation = elab.last_import_explanation("main", main_src);
        assert_eq!(explanation.imports.len(), 2);
        assert!(explanation.imports[0].required);
        assert!(!explanation.imports[1].required);

        // Editing `main` without introducing new upstream identifiers reuses `DemandPrefix` in RAM.
        let edited_src = "\
import used_mod;
import unused_mod;

fn answer() -> Nat { used_fn() }
fn second() -> Nat { used_fn() }
";
        let edited_file = parse_file(edited_src).unwrap();
        let reuse = prefix.try_reuse(
            "main",
            &import_pairs,
            &cache_dir,
            "main",
            edited_src,
            &edited_file,
            LintProfile::Default,
            pool.fork_for(&cache_dir),
            interrupt,
        );
        match reuse {
            DemandReuseResult::Hit { errors, .. } => assert!(errors.is_empty()),
            _ => panic!("expected in-memory DemandPrefix hit on edit"),
        }

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn demand_replay_handles_cyclic_two_module_closure() {
        let dir = temp_dir("unit-cyclic");
        let cache_dir = dir.join("cache");
        let a_src = "\
import b;
fn a_base() -> Nat { 3 }
fn a_calls_b() -> Nat { b_val() }
";
        let b_src = "\
import a;
fn b_val() -> Nat { a_base() }
fn b_unused() -> Nat { 99 }
";
        let user_src = "\
import a;
fn result() -> Nat { a_calls_b() }
";
        std::fs::write(dir.join("a.hthr"), a_src).unwrap();
        std::fs::write(dir.join("b.hthr"), b_src).unwrap();
        std::fs::write(dir.join("user.hthr"), user_src).unwrap();

        let cyclic = loader::load_cyclic_graph(
            &[dir.join("user.hthr").as_path()],
            std::slice::from_ref(&dir),
        )
        .map_err(|e| e.msg)
        .unwrap();
        assert!(cyclic.has_cycles());
        let profiles = vec![LintProfile::Default; cyclic.graph.modules.len()];

        // Warm DeclRecordCache for the `[a, b]` cyclic SCC.
        let dcache = DeclRecordCache::new(&cache_dir);
        let scc_ab = cyclic
            .sccs
            .iter()
            .find(|scc| scc.len() == 2)
            .expect("2-module SCC");
        let specs: Vec<(&str, &str, LintProfile)> = scc_ab
            .iter()
            .map(|&i| {
                let m = &cyclic.graph.modules[i];
                (m.name.as_str(), m.src.as_str(), profiles[i])
            })
            .collect();
        let mut warm = Elaborator::with_prelude().unwrap();
        warm.set_kernel_workers(1);
        let outcome = warm.elab_cyclic_modules_cached(&specs, None, true).unwrap();
        let mut psi_idx = PsiHashIndex::new();
        let scc_names: Vec<&str> = scc_ab
            .iter()
            .map(|&i| cyclic.graph.modules[i].name.as_str())
            .collect();
        dcache
            .save_module_records(&outcome, &scc_names, &warm, &mut psi_idx)
            .unwrap();
        let mut identities = vec![None; cyclic.graph.modules.len()];
        heather_cli::semantic::save_cyclic_scc_clean_stamp(
            &dcache,
            &cyclic,
            &profiles,
            scc_ab,
            &mut identities,
        )
        .expect("saved clean SCC stamp");

        let target_idx = cyclic
            .graph
            .modules
            .iter()
            .position(|m| m.name == "user")
            .unwrap();
        let (sel_dir, plan) = select_cache_dir_cyclic(
            std::slice::from_ref(&cache_dir),
            &cyclic,
            &profiles,
            target_idx,
        )
        .expect("cyclic demand plan");
        assert_eq!(sel_dir, cache_dir);

        let upstream: Vec<(&loader::Module, LintProfile)> = plan
            .ordered_indices
            .iter()
            .copied()
            .filter(|&orig| orig != target_idx)
            .map(|orig| (&cyclic.graph.modules[orig], profiles[orig]))
            .collect();
        let import_pairs: Vec<(String, String)> = upstream
            .iter()
            .map(|(m, _)| (m.name.clone(), m.src.clone()))
            .collect();
        let target_file = parse_file(user_src).unwrap();
        let mut pool = VerdictStorePool::default();
        let res = run_demand_upstream_check(
            &cache_dir,
            pool.fork_for(&cache_dir),
            &upstream,
            (&cyclic.graph.modules[target_idx], profiles[target_idx]),
            &target_file,
            "user",
            MemberCatalog::for_imports(&import_pairs, "user"),
            std::rc::Rc::new(|| false),
        )
        .unwrap();

        let DemandRunResult::Checked { errors, replayed_upstream_items, .. } = res else {
            panic!("expected cyclic demand-first check to succeed");
        };
        assert!(errors.is_empty(), "unexpected errors: {errors:?}");
        // `a_calls_b`, `b_val`, and `a_base` were demanded & replayed; `b_unused` was skipped!
        assert_eq!(replayed_upstream_items, 3);

        let _ = std::fs::remove_dir_all(&dir);
    }

    fn list_files_recursive(root: &Path) -> BTreeSet<PathBuf> {
        let mut out = BTreeSet::new();
        let mut stack = vec![root.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = std::fs::read_dir(&dir) else { continue };
            for entry in entries.flatten() {
                let p = entry.path();
                if p.is_dir() {
                    stack.push(p);
                } else {
                    out.insert(p);
                }
            }
        }
        out
    }

    #[test]
    fn demand_replay_preserves_listed_unused_import_lint_fixes_and_is_read_only() {
        let dir = temp_dir("unit-listed-ro");
        let cache_dir = dir.join("cache");
        let m_src = "\
fn used() -> Nat { 3 }
fn dead1() -> Nat { 4 }
fn dead2() -> Nat { 5 }
fn untouched() -> Nat { 6 }
";
        let main_src = "\
import m::{used, dead1, dead2};

fn answer() -> Nat { used() }
";
        std::fs::write(dir.join("m.hthr"), m_src).unwrap();
        std::fs::write(dir.join("main.hthr"), main_src).unwrap();

        let dcache = DeclRecordCache::new(&cache_dir);
        let mut warm = Elaborator::with_prelude().unwrap();
        warm.set_kernel_workers(1);
        let mut psi_idx = PsiHashIndex::new();
        let outcome = warm
            .elab_cyclic_modules_cached(&[("m", m_src, LintProfile::Default)], None, true)
            .unwrap();
        dcache
            .save_module_records(&outcome, &["m"], &warm, &mut psi_idx)
            .unwrap();
        let key = ModuleCacheKey::for_source(
            "m",
            m_src,
            &ModuleDependencyIdentity::new(Vec::new()),
            LintProfile::Default,
        );
        let iface = DeclRecordCache::clean_stamp_interface(key);
        dcache.save_clean_module_stamp(key, iface).unwrap();

        let files_before = list_files_recursive(&cache_dir);

        let modules = loader::load_overlay(
            &dir.join("main.hthr"),
            std::slice::from_ref(&dir),
            main_src,
        )
        .map_err(|e| e.msg)
        .unwrap();
        let target_idx = modules.len() - 1;
        let upstream = vec![(&modules[0], LintProfile::Default)];
        let import_pairs = vec![(modules[0].name.clone(), modules[0].src.clone())];
        let target_file = parse_file(main_src).unwrap();
        let mut pool = VerdictStorePool::default();

        let res = run_demand_upstream_check(
            &cache_dir,
            pool.fork_for(&cache_dir),
            &upstream,
            (&modules[target_idx], LintProfile::Default),
            &target_file,
            "main",
            MemberCatalog::for_imports(&import_pairs, "main"),
            std::rc::Rc::new(|| false),
        )
        .unwrap();

        let DemandRunResult::Checked { mut elab, errors, .. } = res else {
            panic!("expected demand-first check with listed unused imports to succeed");
        };
        assert!(errors.is_empty(), "{errors:?}");
        let warnings = elab.take_warnings();
        assert_eq!(warnings.len(), 2, "expected dead1 and dead2 warnings: {warnings:?}");
        for w in &warnings {
            assert_eq!(w.lint, heather_elab::Lint::UnusedImport);
            assert!(w.fix.is_some());
        }
        let expl = elab.last_import_explanation("main", main_src);
        assert_eq!(expl.imports.len(), 1);
        assert_eq!(expl.imports[0].used_listed, vec!["used"]);
        assert_eq!(expl.imports[0].unused_listed, vec!["dead1", "dead2"]);

        // Read-only cache consumption: no files were added or removed in `cache_dir`.
        let files_after = list_files_recursive(&cache_dir);
        assert_eq!(files_before, files_after);

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn demand_replay_handles_target_with_multiple_holes_over_cached_upstream() {
        let dir = temp_dir("unit-holes");
        let cache_dir = dir.join("cache");
        let types_src = "\
inductive MyOpt<A> { MyNone, MySome(v: A) }
record Point { x: Nat, y: Nat }
fn untouched() -> Nat { 99 }
";
        let main_src = "\
import mytypes;

fn make_opt() -> MyOpt<Nat> {
    ?h
}

fn make_pt() -> Point {
    ?p
}
";
        std::fs::write(dir.join("mytypes.hthr"), types_src).unwrap();
        std::fs::write(dir.join("main.hthr"), main_src).unwrap();

        let dcache = DeclRecordCache::new(&cache_dir);
        let mut warm = Elaborator::with_prelude().unwrap();
        warm.set_kernel_workers(1);
        let mut psi_idx = PsiHashIndex::new();
        let outcome = warm
            .elab_cyclic_modules_cached(&[("mytypes", types_src, LintProfile::Default)], None, true)
            .unwrap();
        dcache
            .save_module_records(&outcome, &["mytypes"], &warm, &mut psi_idx)
            .unwrap();
        let key = ModuleCacheKey::for_source(
            "mytypes",
            types_src,
            &ModuleDependencyIdentity::new(Vec::new()),
            LintProfile::Default,
        );
        let iface = DeclRecordCache::clean_stamp_interface(key);
        dcache.save_clean_module_stamp(key, iface).unwrap();

        let modules = loader::load_overlay(
            &dir.join("main.hthr"),
            std::slice::from_ref(&dir),
            main_src,
        )
        .map_err(|e| e.msg)
        .unwrap();
        let target_idx = modules.len() - 1;
        let upstream = vec![(&modules[0], LintProfile::Default)];
        let import_pairs = vec![(modules[0].name.clone(), modules[0].src.clone())];
        let target_file = parse_file(main_src).unwrap();
        let mut pool = VerdictStorePool::default();

        let res = run_demand_upstream_check(
            &cache_dir,
            pool.fork_for(&cache_dir),
            &upstream,
            (&modules[target_idx], LintProfile::Default),
            &target_file,
            "main",
            MemberCatalog::for_imports(&import_pairs, "main"),
            std::rc::Rc::new(|| false),
        )
        .unwrap();

        let DemandRunResult::Checked { mut elab, errors, .. } = res else {
            panic!("expected demand-first check with multiple holes to succeed");
        };
        assert_eq!(errors.len(), 2, "expected 2 unsolved-goal errors: {errors:?}");
        let info = elab.take_info();
        let h_at = main_src.find("?h").unwrap();
        let p_at = main_src.find("?p").unwrap();
        let g1 = heather_elab::goal_at(&info, h_at).expect("goal at ?h");
        let g2 = heather_elab::goal_at(&info, p_at).expect("goal at ?p");
        assert!(g1.goal.contains("MyOpt"), "{g1:?}");
        assert!(g2.goal.contains("Point"), "{g2:?}");

        let _ = std::fs::remove_dir_all(&dir);
    }
}
