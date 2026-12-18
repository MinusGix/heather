//! Shared fixtures for the integration tests.
//!
//! Mounted once by each family binary (tests/families/) and `use`d by its
//! member files as `crate::support` — never re-declared with `mod support;`,
//! which would give the member a private copy of every `OnceLock` here
//! (docs/infrastructure/elab-test-families-design.md). Each family uses a different part of
//! it, so unused-item warnings here are expected.
//!
//! Orientation, so nobody greps for these twice (finding the prelude took a
//! four-call hunt in one session, 2026-08-11):
//!
//! - **The test prelude** is `crates/elab/src/prelude.hthr` (`PRELUDE` in
//!   `lib.rs` includes it; `Elaborator::with_prelude` elaborates it). It is
//!   what defines `add`, `List`, `sym`/`trans`/`cong` and friends for every
//!   snippet test — there is no `prelude.hthr` under `lib/`.
//! - **Harness helpers** (`ok`/`bad`/`bare`, and per-file variants) are
//!   local `fn`s at the top of each test file, not shared here — each file
//!   pins its own prelude-plus-fixture combination on purpose.
//! - **The whole-library acceptance tests** (`lib/std`) live in
//!   `lib_algebra.rs` / `lib_list_algos.rs`.
//! - **What a generated-term test must vary**: docs/testing-generated-terms.md.
#![allow(dead_code)]

pub mod parser;

use std::sync::Arc;

use heather_kernel::term::GlobalCtx;

/// The repository root, under which the shared stores live unless
/// `$HEATHER_CACHE_DIR` moves them.
fn repo_root() -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Replay and kernel-gate statistics recorded while building or replaying a
/// test prefix in [`semantic_test_base_at_with_stats`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SemanticBaseStats {
    pub hmi_hits: usize,
    pub hmi_stale_hits: usize,
    pub scc_replayed_modules: usize,
    pub scc_replayed_items: usize,
    pub verdict_checked: usize,
    pub verdict_hits: usize,
    pub verdict_replay_hits: usize,
    pub verdict_statements_checked: usize,
    pub verdict_statement_hits: usize,
}

struct BuiltSemanticBase {
    keys: Vec<u64>,
    image: heather_elab::SemanticImage,
    session: heather_cli::semantic::SessionSnapshot,
    all_acyclic: bool,
}

/// Build an in-process test base from checked semantic module images and
/// `DeclRecordCache` bundles.
///
/// The ordered input is the same dependency-first closure an ordinary test
/// used to elaborate by hand. A cold run checks every source module and
/// publishes beneath `target/semantic-test-images` (beneath
/// `$HEATHER_CACHE_DIR` when set, as for every store here:
/// `heather_cache::store_root`): acyclic modules as `.hmi` images and cyclic
/// SCCs plus post-SCC modules as content-addressed `DeclRecordCache` bundles
/// (`decl-records/*.hscc` and `mod-*.hscc`). A warm run bounded-decodes every
/// stored suffix and, before metadata becomes visible, either has the
/// declaration-verdict store at `target/decl-cache` vouch for each stored
/// definition or kernel-checks it (stored theorems are statement-checked;
/// they carry no proof). The returned elaborator has `NoGate`, so fixture
/// theorems, mutations and controls always reach the real kernel.
///
/// The replay itself runs **once per test process** per module list, and
/// every call forks the resulting image (`SemanticImage::elaborator`), so a
/// test that asks for its prefix per call no longer re-decodes and rechecks
/// the stored images per call (see [`process_base`] on why a per-thread memo
/// does not do this). When a binary asks for overlapping prefixes (e.g.
/// `[logic, bool, nat]` then `[logic, bool, nat, list]`), the longest closed
/// in-process prefix is resumed instead of rebuilding from scratch.
pub fn semantic_test_base(modules: &[(&str, &str)]) -> heather_elab::Elaborator {
    use std::sync::Mutex;
    static BUILT: Mutex<Vec<BuiltSemanticBase>> = Mutex::new(Vec::new());
    let keys = module_entry_keys(modules);
    // Held across the replay, as in `library`.
    let mut built = BUILT.lock().unwrap_or_else(|p| p.into_inner());
    if let Some(entry) = built.iter().find(|e| e.keys == keys) {
        return entry.image.elaborator();
    }
    let (_, is_acyclic, edges) = module_slice_sccs(modules);
    let resume = built
        .iter()
        .filter(|e| {
            let k = e.keys.len();
            can_reuse_prefix(&edges, k)
                && keys.starts_with(&e.keys)
                && (e.all_acyclic || is_acyclic[k..].iter().all(|&a| !a))
        })
        .max_by_key(|e| e.keys.len())
        .map(|e| (e.keys.len(), e.image.elaborator(), &e.session, e.all_acyclic));
    let image_dir = heather_cache::shared_store(&repo_root(), heather_cache::SEMANTIC_TEST_IMAGES);
    let decl_cache_dir = heather_cache::shared_store(&repo_root(), heather_cache::DECL_CACHE);
    let (elab, session, all_acyclic, _) = semantic_test_base_in_with_stores(
        modules,
        image_dir,
        decl_cache_dir,
        resume,
        |_| {},
    );
    let image = elab.semantic_image();
    let fork = image.elaborator();
    built.push(BuiltSemanticBase { keys, image, session, all_acyclic });
    fork
}

/// The identity of one `(name, source)` entry in a module list.
fn module_entry_key(name: &str, src: &str) -> u64 {
    let mut key = Fnv1a::new();
    key.write(name.as_bytes());
    key.write(&[0]);
    key.write(src.as_bytes());
    key.write(&[0]);
    key.0
}

fn module_entry_keys(modules: &[(&str, &str)]) -> Vec<u64> {
    modules.iter().map(|&(name, src)| module_entry_key(name, src)).collect()
}

/// Whether `modules[0..prefix_len]` is a self-contained closed prefix of
/// `modules` (no module in `0..prefix_len` depends on any module in
/// `prefix_len..`), so an already-built `SemanticImage` for `0..prefix_len`
/// can be forked and extended by the remaining SCCs.
fn can_reuse_prefix(edges: &[Vec<usize>], prefix_len: usize) -> bool {
    prefix_len > 0
        && prefix_len < edges.len()
        && edges[..prefix_len]
            .iter()
            .all(|deps| deps.iter().all(|&d| d < prefix_len))
}

/// [`semantic_test_base`] with the elaborator configured *before* the prefix
/// is checked or replayed — for a target whose prefix carries a large checked
/// artifact and pins the gate serial to stay inside the per-process memory
/// rail on a cold run (the showcase calculator's grammar). Setting the width
/// on the returned elaborator would be too late for the cold path.
pub fn semantic_test_base_with(
    modules: &[(&str, &str)],
    configure: impl FnOnce(&mut heather_elab::Elaborator),
) -> heather_elab::Elaborator {
    let dir = heather_cache::shared_store(&repo_root(), heather_cache::SEMANTIC_TEST_IMAGES);
    semantic_test_base_in(modules, dir, configure)
}

/// The isolated-directory form used by the support boundary's own corruption
/// and rebuild controls. Ordinary suites should use [`semantic_test_base`]
/// so they share one content-addressed store beneath `target/` (or
/// `$HEATHER_CACHE_DIR`).
pub fn semantic_test_base_at(
    modules: &[(&str, &str)],
    dir: std::path::PathBuf,
) -> heather_elab::Elaborator {
    semantic_test_base_in(modules, dir, |_| {})
}

/// Isolated-store form returning both the checked [`heather_elab::Elaborator`]
/// (sealed to `NoGate`) and exact cache/verdict replay counters.
pub fn semantic_test_base_at_with_stats(
    modules: &[(&str, &str)],
    image_dir: std::path::PathBuf,
    decl_cache_dir: std::path::PathBuf,
) -> (heather_elab::Elaborator, SemanticBaseStats) {
    let (elab, _, _, stats) = semantic_test_base_in_with_stores(
        modules,
        image_dir,
        decl_cache_dir,
        None,
        |_| {},
    );
    (elab, stats)
}

/// Partition an in-memory `modules: &[(&str, &str)]` slice into Tarjan SCCs
/// (dependencies before dependents) over the import edges among modules in the
/// slice, plus the maximal acyclic prefix (`is_acyclic[i]` is true iff module
/// `i` is in a non-self-cyclic singleton SCC whose transitive dependencies
/// within the slice are all acyclic).
fn module_slice_sccs(modules: &[(&str, &str)]) -> (Vec<Vec<usize>>, Vec<bool>, Vec<Vec<usize>>) {
    use std::collections::BTreeMap;
    let canon_names: Vec<String> = modules
        .iter()
        .map(|&(name, _)| heather_elab::canonical_module_name(name))
        .collect();
    let by_name: BTreeMap<&str, usize> = canon_names
        .iter()
        .enumerate()
        .map(|(i, n)| (n.as_str(), i))
        .collect();

    let mut edges: Vec<Vec<usize>> = Vec::with_capacity(modules.len());
    for (i, &(_, src)) in modules.iter().enumerate() {
        let cur = &canon_names[i];
        let mut deps: Vec<usize> = Vec::new();
        let mut bound_quals: Vec<String> = Vec::new();
        for imp in heather_syntax::leading_imports(src) {
            let Ok(dep) = heather_elab::resolve_relative_module_name(cur, &imp.module) else {
                continue;
            };
            if !imp.tactic {
                let short = imp
                    .alias
                    .as_ref()
                    .map(|(a, _)| a.as_str())
                    .unwrap_or_else(|| heather_elab::module_leaf(&dep));
                if !bound_quals.iter().any(|q| q == short) {
                    bound_quals.push(short.to_string());
                }
            }
            if dep == heather_elab::PRELUDE_MODULE {
                continue;
            }
            if let Some(&j) = by_name.get(dep.as_str())
                && !deps.contains(&j)
            {
                deps.push(j);
            }
        }
        for written in heather_syntax::written_paths(src) {
            let mut candidate: &str = &written;
            loop {
                if let Some(canon_mod) = heather_elab::resolve_relative_prefix(cur, candidate) {
                    if canon_mod == *cur
                        || canon_mod == heather_elab::PRELUDE_MODULE
                        || (!candidate.contains("::")
                            && candidate != "self"
                            && candidate != "super"
                            && bound_quals.iter().any(|q| q == &canon_mod))
                    {
                        break;
                    }
                    if let Some(&j) = by_name.get(canon_mod.as_str()) {
                        if !deps.contains(&j) {
                            deps.push(j);
                        }
                        break;
                    }
                }
                match candidate.rsplit_once("::") {
                    Some((shorter, _)) => candidate = shorter,
                    None => break,
                }
            }
        }
        edges.push(deps);
    }

    // Mirror the loader before partitioning into acyclic and cyclic work.
    // Otherwise an apparently independent client runs before a cyclic
    // common prelude and loses its qualified-only dependencies.
    if let Some(&common) = by_name.get(heather_elab::COMMON_MODULE) {
        let mut inside = vec![false; modules.len()];
        let mut todo = vec![common];
        while let Some(i) = todo.pop() {
            if !inside[i] {
                inside[i] = true;
                todo.extend_from_slice(&edges[i]);
            }
        }
        for (i, deps) in edges.iter_mut().enumerate() {
            if !inside[i] && !deps.contains(&common) {
                deps.insert(0, common);
            }
        }
    }
    let name_refs: Vec<&str> = canon_names.iter().map(String::as_str).collect();
    let sccs = heather_cli::loader::tarjan_sccs(modules.len(), &edges, &name_refs);
    let mut is_acyclic = vec![false; modules.len()];
    for scc in &sccs {
        if scc.len() == 1 {
            let i = scc[0];
            if !edges[i].contains(&i) && edges[i].iter().all(|&d| is_acyclic[d]) {
                is_acyclic[i] = true;
            }
        }
    }
    (sccs, is_acyclic, edges)
}

fn check_module_in_session(
    session: &mut heather_cli::semantic::SemanticSession,
    elab: &mut heather_elab::Elaborator,
    name: &str,
    src: &str,
) {
    let module = heather_cli::loader::Module {
        name: name.into(),
        path: std::path::PathBuf::from(format!("{name}.hthr")),
        src: src.into(),
    };
    let outcome = session.check(
        elab,
        &module,
        heather_elab::LintProfile::Default,
    );
    for notice in &outcome.notices {
        eprintln!("semantic-test-images: {notice}");
    }
    if !outcome.errors.is_empty() {
        let rendered = outcome
            .errors
            .iter()
            .map(|error| error.render(src))
            .collect::<Vec<_>>()
            .join("\n\n");
        panic!("{name} did not check:\n{rendered}");
    }
}

fn configured_freshness() -> heather_cache::module_image::ImageFreshness {
    // `HEATHER_SEMANTIC_IMAGES=accept-stale` (the fast lane, set by
    // scripts/test) replays images an earlier build of the compiler wrote
    // instead of rebuilding every prefix after each Rust edit. A replayed
    // binding is vouched for by the verdict store or kernel-checked; what
    // the fast lane gives up is exercising the *current* frontend on
    // unchanged library modules, which the full lane's exact policy restores.
    match std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() {
        Ok("accept-stale") => heather_cache::module_image::ImageFreshness::AcceptStale,
        _ => heather_cache::module_image::ImageFreshness::Exact,
    }
}

fn semantic_test_base_in(
    modules: &[(&str, &str)],
    dir: std::path::PathBuf,
    configure: impl FnOnce(&mut heather_elab::Elaborator),
) -> heather_elab::Elaborator {
    let decl_cache = heather_cache::shared_store(&repo_root(), heather_cache::DECL_CACHE);
    let (elab, _, _, _) = semantic_test_base_in_with_stores(modules, dir, decl_cache, None, configure);
    elab
}

fn semantic_test_base_in_with_stores(
    modules: &[(&str, &str)],
    dir: std::path::PathBuf,
    decl_cache: std::path::PathBuf,
    resume: Option<(usize, heather_elab::Elaborator, &heather_cli::semantic::SessionSnapshot, bool)>,
    configure: impl FnOnce(&mut heather_elab::Elaborator),
) -> (
    heather_elab::Elaborator,
    heather_cli::semantic::SessionSnapshot,
    bool,
    SemanticBaseStats,
) {
    let freshness = configured_freshness();
    let (start_idx, mut elab, mut session) = match resume {
        Some((k, elab, snap, _)) => (
            k,
            elab,
            heather_cli::semantic::SemanticSession::from_snapshot(
                snap,
                Some(dir.clone()),
                freshness,
            ),
        ),
        None => (
            0,
            heather_elab::Elaborator::with_prelude().expect("prelude"),
            heather_cli::semantic::SemanticSession::new(Some(dir.clone()))
                .with_freshness(freshness),
        ),
    };
    configure(&mut elab);
    // The checked-in prefix goes through the declaration-verdict store as
    // well (`with_decl_cache`'s trust argument, below): a replayed image's
    // stored definitions ask the store the question the cold gate answered
    // (`docs/kernel/parallel-kernel-gate-design.md` §5.3), so a binary that replays
    // an unchanged prefix no longer rechecks every body per process. The
    // gate is sealed to `NoGate` before the caller's own content, as ever.
    let (cache, rejected) = heather_cache::Cache::open(decl_cache.clone());
    if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
        eprintln!("decl-cache: {msg}");
    }
    let cache = Arc::new(cache);
    elab.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    let (sccs, is_acyclic, _edges) = module_slice_sccs(modules);
    let all_acyclic = is_acyclic.iter().all(|&a| a);
    let mut scc_replayed_modules = 0usize;
    let mut scc_replayed_items = 0usize;
    if all_acyclic {
        for &(name, src) in &modules[start_idx..] {
            check_module_in_session(&mut session, &mut elab, name, src);
        }
    } else {
        // Keep the `.hmi` fast path for the maximal acyclic prefix.
        for scc in &sccs {
            if scc.len() == 1 && is_acyclic[scc[0]] {
                let idx = scc[0];
                if idx < start_idx {
                    continue;
                }
                let (name, src) = modules[idx];
                check_module_in_session(&mut session, &mut elab, name, src);
            }
        }
        // Replay or elaborate cyclic SCCs and post-SCC downstream modules
        // through `DeclRecordCache` so cross-binary runs reuse cached SCC
        // bundles and per-declaration records with full verdict-store vouching.
        let dcache = heather_cache::decl_cache::DeclRecordCache::new(&dir);
        let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
        for scc in &sccs {
            if scc.len() == 1 && is_acyclic[scc[0]] {
                continue;
            }
            if scc.iter().all(|&i| i < start_idx) {
                continue;
            }
            let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                .iter()
                .map(|&i| {
                    let (name, src) = modules[i];
                    (name, src, heather_elab::LintProfile::Default)
                })
                .collect();
            let upstream = psi_index.world_digest(&elab);
            let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                &specs,
                &upstream,
                false,
                false,
            );
            let scc_id = heather_cache::decl_cache::SccId::compute(&specs);
            if let Some(bundle) = dcache.load_exact(exact_key, freshness)
                && heather_cache::decl_cache::replay_exact_scc(&mut elab, &bundle, &mut psi_index)
                    .is_ok()
            {
                elab.take_warnings();
                scc_replayed_modules += scc.len();
                continue;
            }
            let prev_bundle = dcache.load_latest(scc_id, freshness);
            let res = match &prev_bundle {
                Some(prev) => {
                    let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::new(
                        prev,
                        &mut psi_index,
                    );
                    elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                }
                None => elab.elab_cyclic_modules_cached(&specs, None, true),
            };
            match res {
                Ok(outcome) => {
                    elab.take_omega_reports();
                    elab.take_warnings();
                    scc_replayed_items += outcome.replayed_items;
                    let _ = dcache.save(exact_key, scc_id, &outcome, &elab, &mut psi_index);
                    let canon_mods: Vec<String> = scc
                        .iter()
                        .map(|&i| heather_elab::canonical_module_name(modules[i].0))
                        .collect();
                    let mod_refs: Vec<&str> = canon_mods.iter().map(String::as_str).collect();
                    let _ = dcache.save_module_records(&outcome, &mod_refs, &elab, &mut psi_index);
                }
                Err((fail_pos, err)) => {
                    let (name, src, _) = specs[fail_pos];
                    panic!("{name} did not check:\n{}", err.render(src));
                }
            }
        }
    }
    elab.set_gate(Arc::new(heather_elab::gate::NoGate));
    elab.take_warnings();
    elab.take_omega_reports();
    if let Err(err) = cache.save() {
        eprintln!("decl-cache: could not write {}: {err}", decl_cache.display());
    }
    let n = cache.counts();
    let stats = SemanticBaseStats {
        hmi_hits: session.hits(),
        hmi_stale_hits: session.stale_hits(),
        scc_replayed_modules,
        scc_replayed_items,
        verdict_checked: n.checked,
        verdict_hits: n.hits,
        verdict_replay_hits: n.replay_hits,
        verdict_statements_checked: n.statements_checked,
        verdict_statement_hits: n.statement_hits,
    };
    if std::env::var_os("HEATHER_SEMANTIC_FIXTURE_STATS").is_some() {
        eprintln!(
            "semantic-test-images: {} module{} safely replayed ({} from another build), \
             {} cyclic/post-SCC module{} replayed ({} incremental items); \
             {} declaration{} kernel-checked, {} accepted from cache",
            stats.hmi_hits,
            if stats.hmi_hits == 1 { "" } else { "s" },
            stats.hmi_stale_hits,
            stats.scc_replayed_modules,
            if stats.scc_replayed_modules == 1 { "" } else { "s" },
            stats.scc_replayed_items,
            stats.verdict_checked,
            if stats.verdict_checked == 1 { "" } else { "s" },
            stats.verdict_hits,
        );
    }
    let snap = session.snapshot_compact(4, true);
    (elab, snap, all_acyclic, stats)
}

/// Gate used by [`DemandTestBase::check_probe`]: vouches ONLY for `DeclRecord`
/// replay bindings originating from prefix modules (`{prefix_mod}#{digits}`
/// from `module_delta::recheck_extension` and `admits_statement`). Every
/// freshly elaborated probe declaration faces the real kernel (`NoGate`) and
/// never writes into the verdict store.
struct PrefixReplayOnlyGate {
    inner: Arc<dyn heather_elab::gate::KernelGate>,
    prefix_modules: std::collections::BTreeSet<String>,
    probe_checked: Arc<std::sync::atomic::AtomicUsize>,
}

impl PrefixReplayOnlyGate {
    fn new(
        inner: Arc<dyn heather_elab::gate::KernelGate>,
        prefix_modules: std::collections::BTreeSet<String>,
    ) -> (Self, Arc<std::sync::atomic::AtomicUsize>) {
        let probe_checked = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        (
            Self {
                inner,
                prefix_modules,
                probe_checked: Arc::clone(&probe_checked),
            },
            probe_checked,
        )
    }

    fn is_prefix_replay_item(&self, name: &str) -> bool {
        name.rsplit_once('#').is_some_and(|(m, idx)| {
            self.prefix_modules.contains(m)
                && !idx.is_empty()
                && idx.bytes().all(|b| b.is_ascii_digit())
        })
    }
}

impl heather_elab::gate::KernelGate for PrefixReplayOnlyGate {
    fn admits(&self, psi: &GlobalCtx, item: &heather_elab::gate::GateItem<'_>) -> bool {
        if self.is_prefix_replay_item(item.name) {
            self.inner.admits(psi, item)
        } else {
            self.probe_checked
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            false
        }
    }

    fn accepted(
        &self,
        psi: &GlobalCtx,
        item: &heather_elab::gate::GateItem<'_>,
        unsealed: &[usize],
        glued: &[usize],
    ) {
        if self.is_prefix_replay_item(item.name) {
            self.inner.accepted(psi, item, unsealed, glued);
        }
    }

    fn assumption(
        &self,
        psi: &GlobalCtx,
        name: &str,
        binding: &heather_kernel::term::GlobalBinding,
    ) {
        self.inner.assumption(psi, name, binding);
    }

    fn abandon(&self, psi: &GlobalCtx) {
        self.inner.abandon(psi);
    }

    fn admits_statement(
        &self,
        psi: &GlobalCtx,
        binding: &heather_kernel::term::GlobalBinding,
    ) -> bool {
        self.inner.admits_statement(psi, binding)
    }

    fn statement_accepted(
        &self,
        psi: &GlobalCtx,
        binding: &heather_kernel::term::GlobalBinding,
        unsealed: &[usize],
    ) {
        self.inner.statement_accepted(psi, binding, unsealed);
    }

    fn fork_for_worker(&self) -> Option<Arc<dyn heather_elab::gate::KernelGate>> {
        let inner = self.inner.fork_for_worker()?;
        Some(Arc::new(Self {
            inner,
            prefix_modules: self.prefix_modules.clone(),
            probe_checked: Arc::clone(&self.probe_checked),
        }))
    }
}

/// Outcome of checking one probe module on demand against a
/// `DeclRecordCache`-backed prefix via [`DemandTestBase::check_probe`].
pub struct DemandProbeOutcome {
    pub elab: heather_elab::Elaborator,
    pub replayed_items: usize,
    pub elaborated_items: usize,
    pub prefix_verdict_checked: usize,
    pub prefix_verdict_hits: usize,
    pub probe_kernel_checked: usize,
}

/// Demand-first `DeclRecordCache` test fixture: warms a checked-in prefix into
/// `DeclRecordCache` (`mod-*.hscc`, exact `.hscc`, and `clean-*.hsc` stamps)
/// and checks probe modules on demand, materializing only the demanded
/// declaration cone while running the probe module itself under `NoGate`.
pub struct DemandTestBase {
    prefix: Vec<(String, String)>,
    image_dir: std::path::PathBuf,
    decl_cache_dir: std::path::PathBuf,
}

/// Construct a [`DemandTestBase`] backed by the shared workspace stores
/// (`target/semantic-test-images` and `target/decl-cache`).
pub fn demand_test_base(prefix: &[(&str, &str)]) -> DemandTestBase {
    let image_dir = heather_cache::shared_store(&repo_root(), heather_cache::SEMANTIC_TEST_IMAGES);
    let decl_cache_dir = heather_cache::shared_store(&repo_root(), heather_cache::DECL_CACHE);
    demand_test_base_at(prefix, image_dir, decl_cache_dir)
}

/// Construct a [`DemandTestBase`] backed by caller-owned isolated stores (for
/// cold/warm/invalidation controls).
pub fn demand_test_base_at(
    prefix: &[(&str, &str)],
    image_dir: std::path::PathBuf,
    decl_cache_dir: std::path::PathBuf,
) -> DemandTestBase {
    DemandTestBase {
        prefix: prefix
            .iter()
            .map(|&(n, s)| (n.to_string(), s.to_string()))
            .collect(),
        image_dir,
        decl_cache_dir,
    }
}

impl DemandTestBase {
    fn compute_acyclic_keys(
        modules: &[(&str, &str)],
        sccs: &[Vec<usize>],
        is_acyclic: &[bool],
        edges: &[Vec<usize>],
    ) -> Vec<Option<heather_cache::module_image::ModuleCacheKey>> {
        use std::collections::BTreeSet;
        let mut reachable: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); modules.len()];
        let mut keys: Vec<Option<heather_cache::module_image::ModuleCacheKey>> =
            vec![None; modules.len()];
        let mut ifaces: Vec<Option<[u8; 32]>> = vec![None; modules.len()];
        for scc in sccs {
            if scc.len() != 1 || !is_acyclic[scc[0]] {
                continue;
            }
            let i = scc[0];
            let mut deps = BTreeSet::new();
            for &d in &edges[i] {
                deps.insert(d);
                for &t in &reachable[d] {
                    deps.insert(t);
                }
            }
            let ordered_hashes: Vec<[u8; 32]> = deps
                .iter()
                .filter_map(|&d| ifaces[d])
                .collect();
            if ordered_hashes.len() == deps.len() {
                let dep_id = heather_elab::ModuleDependencyIdentity::new(ordered_hashes);
                let canon = heather_elab::canonical_module_name(modules[i].0);
                let key = heather_cache::module_image::ModuleCacheKey::for_source(
                    &canon,
                    modules[i].1,
                    &dep_id,
                    heather_elab::LintProfile::Default,
                );
                let iface = heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
                keys[i] = Some(key);
                ifaces[i] = Some(iface);
            }
            reachable[i] = deps;
        }
        keys
    }

    /// Ensure the prefix's per-module `DeclRecord`s, `CleanModuleStamp`s, and
    /// kernel verdicts are warmed on disk. On an already-warm acyclic prefix,
    /// performs only 136-byte clean-stamp and 40-byte record-header probes.
    pub fn warm(&self) {
        let freshness = configured_freshness();
        let mods: Vec<(&str, &str)> = self
            .prefix
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str()))
            .collect();
        let (sccs, is_acyclic, edges) = module_slice_sccs(&mods);
        let dcache = heather_cache::decl_cache::DeclRecordCache::new(&self.image_dir);
        let acyclic_keys = Self::compute_acyclic_keys(&mods, &sccs, &is_acyclic, &edges);

        // Fast header-only check when every module is acyclic and already
        // stamped clean with persisted `mod-*.hscc` records.
        if is_acyclic.iter().all(|&a| a) {
            let all_warm = (0..mods.len()).all(|i| {
                let canon = heather_elab::canonical_module_name(mods[i].0);
                acyclic_keys[i].is_some_and(|k| {
                    dcache.peek_clean_module_interface(k, freshness).is_some()
                }) && dcache.has_module_records(&canon, freshness)
            });
            if all_warm {
                return;
            }
        }

        let mut elab = heather_elab::Elaborator::with_prelude().expect("prelude");
        let (cache, rejected) = heather_cache::Cache::open(self.decl_cache_dir.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("decl-cache: {msg}");
        }
        let cache = Arc::new(cache);
        elab.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
        let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
        for scc in &sccs {
            let specs: Vec<(&str, &str, heather_elab::LintProfile)> = scc
                .iter()
                .map(|&i| (mods[i].0, mods[i].1, heather_elab::LintProfile::Default))
                .collect();
            let canon_mods: Vec<String> = scc
                .iter()
                .map(|&i| heather_elab::canonical_module_name(mods[i].0))
                .collect();
            let upstream = psi_index.world_digest(&elab);
            let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                &specs,
                &upstream,
                false,
                false,
            );
            let scc_id = heather_cache::decl_cache::SccId::compute(&specs);
            let all_have_records = canon_mods
                .iter()
                .all(|m| dcache.has_module_records(m, freshness));
            if all_have_records
                && let Some(bundle) = dcache.load_exact(exact_key, freshness)
                && heather_cache::decl_cache::replay_exact_scc(&mut elab, &bundle, &mut psi_index)
                    .is_ok()
            {
                elab.take_warnings();
                if scc.len() == 1
                    && let Some(key) = acyclic_keys[scc[0]]
                {
                    let iface =
                        heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
                    let _ = dcache.save_clean_module_stamp(key, iface);
                }
                continue;
            }
            let prev_bundle = dcache.load_latest(scc_id, freshness);
            let res = match &prev_bundle {
                Some(prev) => {
                    let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::new(
                        prev,
                        &mut psi_index,
                    );
                    elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                }
                None => elab.elab_cyclic_modules_cached(&specs, None, true),
            };
            match res {
                Ok(outcome) => {
                    elab.take_omega_reports();
                    elab.take_warnings();
                    let _ = dcache.save(exact_key, scc_id, &outcome, &elab, &mut psi_index);
                    let mod_refs: Vec<&str> = canon_mods.iter().map(String::as_str).collect();
                    let _ = dcache.save_module_records(&outcome, &mod_refs, &elab, &mut psi_index);
                    if scc.len() == 1
                        && let Some(key) = acyclic_keys[scc[0]]
                    {
                        let iface =
                            heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
                        let _ = dcache.save_clean_module_stamp(key, iface);
                    }
                }
                Err((fail_pos, err)) => {
                    let (name, src, _) = specs[fail_pos];
                    panic!("{name} did not check:\n{}", err.render(src));
                }
            }
        }
        elab.set_gate(Arc::new(heather_elab::gate::NoGate));
        if let Err(err) = cache.save() {
            eprintln!(
                "decl-cache: could not write {}: {err}",
                self.decl_cache_dir.display()
            );
        }
    }

    /// Check `probe_name` (`probe_src`) on demand against this prefix.
    ///
    /// Only prefix declarations transitively demanded by `probe_src` are
    /// materialized (replaying from `DeclRecordCache` when cached and vouched
    /// through the verdict store). Every declaration in `probe_name` itself is
    /// elaborated fresh, checked by the real kernel under `NoGate`, and never
    /// recorded into either `DeclRecordCache` or the verdict store.
    pub fn check_probe(
        &self,
        probe_name: &str,
        probe_src: &str,
    ) -> Result<DemandProbeOutcome, heather_elab::ElabError> {
        let freshness = configured_freshness();
        let canon_probe = heather_elab::canonical_module_name(probe_name);
        let prefix_modules: std::collections::BTreeSet<String> = self
            .prefix
            .iter()
            .map(|(n, _)| heather_elab::canonical_module_name(n))
            .collect();
        assert!(
            !prefix_modules.contains(&canon_probe),
            "probe module `{probe_name}` must not collide with a prefix module name"
        );

        let mut elab = heather_elab::Elaborator::with_prelude().expect("prelude");
        let (cache, rejected) = heather_cache::Cache::open(self.decl_cache_dir.clone());
        if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
            eprintln!("decl-cache: {msg}");
        }
        let cache = Arc::new(cache);
        let (gate, probe_checked) = PrefixReplayOnlyGate::new(
            Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>,
            prefix_modules.clone(),
        );
        elab.set_gate(Arc::new(gate) as Arc<dyn heather_elab::gate::KernelGate>);

        let dcache = heather_cache::decl_cache::DeclRecordCache::new(&self.image_dir);
        let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
        // Load `DeclRecord` bundles strictly for prefix modules — never for the probe.
        let loaded_bundles: Vec<heather_cache::decl_cache::LoadedSccBundle> = prefix_modules
            .iter()
            .filter_map(|m| dcache.load_module_records(m, freshness))
            .collect();
        let bundle_refs: Vec<&heather_cache::decl_cache::LoadedSccBundle> =
            loaded_bundles.iter().collect();

        let mut all_specs: Vec<(&str, &str, heather_elab::LintProfile)> = self
            .prefix
            .iter()
            .map(|(n, s)| (n.as_str(), s.as_str(), heather_elab::LintProfile::Default))
            .collect();
        let probe_idx = all_specs.len();
        all_specs.push((probe_name, probe_src, heather_elab::LintProfile::Default));

        let res = if bundle_refs.is_empty() {
            elab.elab_modules_on_demand(&all_specs, &[probe_idx], None, true)
        } else {
            let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::from_bundles(
                bundle_refs,
                &mut psi_index,
            );
            elab.elab_modules_on_demand(&all_specs, &[probe_idx], Some(&mut prov), true)
        };

        // Seal to `NoGate` regardless of outcome.
        elab.set_gate(Arc::new(heather_elab::gate::NoGate));
        match res {
            Ok(outcome) => {
                elab.take_omega_reports();
                // Persist only prefix `DeclRecord`s newly demanded by this probe,
                // never the probe module itself.
                let prefix_only_records: Vec<heather_elab::DeclRecord> = outcome
                    .records
                    .iter()
                    .filter(|r| r.module != canon_probe)
                    .cloned()
                    .collect();
                if !prefix_only_records.is_empty() {
                    let prefix_outcome = heather_elab::CyclicElabOutcome {
                        warnings: Vec::new(),
                        scopes: Vec::new(),
                        reexport_aliases: Vec::new(),
                        records: prefix_only_records,
                        replayed_items: outcome.replayed_items,
                        elaborated_items: outcome.elaborated_items,
                        has_dynamic_items: outcome.has_dynamic_items,
                    };
                    let _ = dcache.save_module_records(&prefix_outcome, &[], &elab, &mut psi_index);
                }
                if let Err(err) = cache.save() {
                    eprintln!(
                        "decl-cache: could not write {}: {err}",
                        self.decl_cache_dir.display()
                    );
                }
                let counts = cache.counts();
                Ok(DemandProbeOutcome {
                    elab,
                    replayed_items: outcome.replayed_items,
                    elaborated_items: outcome.elaborated_items,
                    prefix_verdict_checked: counts.checked,
                    prefix_verdict_hits: counts.hits,
                    probe_kernel_checked: probe_checked
                        .load(std::sync::atomic::Ordering::Relaxed),
                })
            }
            Err((_, err)) => {
                elab.take_omega_reports();
                elab.take_warnings();
                Err(err)
            }
        }
    }
}

/// The Nat arithmetic + Id lemma suite: stress-proof-suite item 1, and the
/// corpus the determinism/golden-hash tests elaborate. Lives here rather
/// than in `nat_suite.rs` so that both targets pin the *same* source — a
/// golden hash of a private copy would drift silently from the suite it
/// claims to describe.
///
/// These are the **stage-1 explicit forms**: `as λ z => M` motives spelled
/// out, and endpoints to the (now implicit-parametered) prelude lemmas
/// supplied positionally via `@` (issues/elab-stage2-metas.md). The
/// annotation-free stage-2 forms live in `implicit_args.rs`.
pub const NAT_SUITE: &str = r#"
fn add(m: Nat, n: Nat) -> Nat {
    match m {
        Zero => n,
        Succ(k, ih) => Succ(ih),
    }
}

theorem add_zero(n: Nat): add(n, 0) = n {
    match n as λ z => add(z, 0) = z {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, 0), k, ih),
    }
}

theorem add_succ(m: Nat, n: Nat): add(m, Succ(n)) = Succ(add(m, n)) {
    match m as λ z => add(z, Succ(n)) = Succ(add(z, n)) {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(k, Succ(n)), Succ(add(k, n)), ih),
    }
}

theorem add_comm(m: Nat, n: Nat): add(m, n) = add(n, m) {
    match m as λ z => add(z, n) = add(n, z) {
        Zero => @sym(add(n, 0), n, add_zero(n)),
        Succ(k, ih) => @trans(
            Succ(add(k, n)),
            Succ(add(n, k)),
            add(n, Succ(k)),
            @Nat::cong_succ(add(k, n), add(n, k), ih),
            @sym(add(n, Succ(k)), Succ(add(n, k)), add_succ(n, k))
        ),
    }
}

theorem add_assoc(a: Nat, b: Nat, c: Nat): add(add(a, b), c) = add(a, add(b, c)) {
    match a as λ z => add(add(z, b), c) = add(z, add(b, c)) {
        Zero => refl,
        Succ(k, ih) => @Nat::cong_succ(add(add(k, b), c), add(k, add(b, c)), ih),
    }
}
"#;

/// The checked-in library prefix of a test, gated through the shared
/// declaration cache at `target/decl-cache`
/// (`issues/elaborator-snapshot-across-test-binaries.md`): identical prefix
/// work, re-kernel-checked once per binary otherwise. The CLI already owns
/// the mechanism that makes paying it once sound — the content-addressed
/// declaration cache behind `heather check --cache` (docs/infrastructure/cache-v1-design.md)
/// — and the elaborator exposes the seam it installs through
/// (`Elaborator::set_gate`).
///
/// The trust argument is the cache's own (design doc §6): an entry is
/// recorded only when *this* kernel — the `KERNEL_SEMANTICS` fingerprint,
/// computed by the cache crate's build script over `crates/kernel/src` —
/// accepted exactly this elaborated content against exactly these referents'
/// interface hashes. A changed library file, prelude or elaboration output
/// changes every downstream key (a miss, a full check); a changed kernel
/// finds no section of its own and says so on open (other kernels' sections
/// are kept for them, `issues/verdict-store-one-kernel.md`). `DEFAULT_FUEL` is a
/// `crates/kernel/src` constant, so the fuel caveat of
/// `issues/cache-verdicts-omit-check-settings.md` is covered by the
/// fingerprint for as long as fuel stays one.
///
/// **The gate never covers generated or mutated content.** Callers wrap
/// exactly the checked-in prefix elaborations; on return the gate is `NoGate`
/// again, so every generated emission, fixture `fn` and mutant is
/// kernel-checked in full on every run (docs/testing-generated-terms.md keeps
/// its teeth).
///
/// Cold path: nothing to pre-run — a fresh checkout (or `cargo clean`)
/// simply records on first use and reuses after. Concurrent tests race the
/// final save (atomic via rename, last writer wins); a lost update costs a
/// re-check on the next run, never a wrong answer.
pub fn with_decl_cache(e: &mut heather_elab::Elaborator, prefix: impl FnOnce(&mut heather_elab::Elaborator)) {
    let dir = heather_cache::shared_store(&repo_root(), heather_cache::DECL_CACHE);
    let (cache, rejected) = heather_cache::Cache::open(dir.clone());
    // A discarded store says why (a changed kernel, a corrupt file): the one
    // thing a cache must never do is quietly do nothing.
    if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
        eprintln!("decl-cache: {msg}");
    }
    let cache = Arc::new(cache);
    e.set_gate(Arc::clone(&cache) as Arc<dyn heather_elab::gate::KernelGate>);
    prefix(e);
    // Seal: from here on the kernel sees everything again.
    e.set_gate(Arc::new(heather_elab::gate::NoGate));
    let n = cache.counts();
    eprintln!(
        "decl-cache: {} declaration{} kernel-checked, {} accepted from cache",
        n.checked,
        if n.checked == 1 { "" } else { "s" },
        n.hits
    );
    if let Err(err) = cache.save() {
        eprintln!("decl-cache: could not write {}: {err}", dir.display());
    }
}

/// A binary's fixed base, built by `build` **once per test process** and
/// forked on every call (`SemanticImage::elaborator`: fresh attempt, report,
/// policy and gate state around the shared committed prefix).
///
/// Keep such a base in a process-wide `static … OnceLock`, never in a
/// `thread_local!`: libtest runs every test on a thread of its own, so a
/// thread-local "once per worker" base is rebuilt by every test. Until
/// 2026-10-21 thirty-three binaries did exactly that
/// (`issues/suite-full-lane-cost-2026-10.md`). `OnceLock` also makes the
/// other tests wait for the first build instead of replaying a cold store
/// beside it. A build that fails is kept as its message, so every test
/// reports it.
pub fn process_base(
    slot: &'static std::sync::OnceLock<Result<heather_elab::SemanticImage, String>>,
    build: impl FnOnce() -> Result<heather_elab::Elaborator, String>,
) -> Result<heather_elab::Elaborator, String> {
    slot.get_or_init(|| build().map(|e| e.semantic_image()))
        .as_ref()
        .map(heather_elab::SemanticImage::elaborator)
        .map_err(Clone::clone)
}

/// What a refusal test expects to be refused for (`docs/test-value-audit.md`
/// §3.6, `issues/refusal-tests-pin-their-reason.md`). A test that only asks
/// for *an* error passes when its source fails for any reason, a renamed
/// lemma or a missing import included, and keeps passing while it tests
/// nothing; every refusal names one of these instead.
#[derive(Clone, Copy)]
pub enum Refusal<'a> {
    /// The kernel rejected an elaborated declaration.
    Kernel,
    /// A checking mismatch: a term whose type is not the one expected at its
    /// position (`… is expected here`). What a lemma cited at the wrong
    /// statement, or a wrong literal, is refused with.
    Mismatch,
    /// The rendered error says this.
    Says(&'a str),
}

/// Elaborate `src` as module `name` and assert it is refused for `why`;
/// returns the rendered error. Besides the reason, the error must not be one
/// that an incidental slip produces: a parse error, an unbound name or an
/// unresolved import is accepted only when `Says` asks for it by name.
pub fn assert_refused(e: &mut heather_elab::Elaborator, name: &str, src: &str, why: Refusal) -> String {
    let err = match e.elab_module_source(name, src) {
        Ok(()) => panic!("{name}: expected a refusal, but it elaborated:\n{src}"),
        Err(err) => err,
    };
    let rendered = err.render(src);
    // A slip is judged on the headline only: an instance search's trace can
    // quote a candidate rejected for an unimported qualifier.
    let headline = rendered.lines().find(|l| !l.trim().is_empty()).unwrap_or("");
    let incidental = matches!(err, heather_elab::ElabError::Parse(_))
        || ["unbound name", "cannot find module", "neither an imported module", "is ambiguous"]
            .iter()
            .any(|slip| headline.contains(slip));
    // A conversion refusal that no recorded site explains is an elaborator
    // gap (`KernelSite::Unrecorded`,
    // issues/elab-accepts-conjunction-for-equation.md), never a refusal to
    // pin, whatever `why` says of it: the test fails until the route that
    // placed the term records its site.
    assert!(
        !matches!(err, heather_elab::ElabError::Kernel { site: heather_elab::KernelSite::Unrecorded, .. }),
        "{name}: the kernel's refusal is at no recorded site (an elaborator gap), got:\n{rendered}"
    );
    match why {
        Refusal::Kernel => assert!(
            matches!(err, heather_elab::ElabError::Kernel { .. }),
            "{name}: expected the kernel's refusal, got:\n{rendered}"
        ),
        Refusal::Mismatch => assert!(
            !incidental && rendered.contains("is expected here"),
            "{name}: expected a checking mismatch, got:\n{rendered}"
        ),
        Refusal::Says(fragment) => assert!(
            rendered.contains(fragment) && (!incidental || ["unbound", "module", "ambiguous", "parse"].iter().any(|s| fragment.contains(s))),
            "{name}: expected an error saying `{fragment}`, got:\n{rendered}"
        ),
    }
    rendered
}

/// `modules` elaborated from source on top of the prelude **once per test
/// process**, and every call a fork of that checked state
/// (`issues/suite-tests-reelaborate-library-modules.md`).
///
/// The checks are exactly the hand-written loop's — the current frontend
/// and the real kernel over every module's source, no image replay — only
/// not repeated by every test of the binary: `list` alone was re-elaborated
/// by 108 tests in about twenty binaries. A fork shares the committed prefix
/// and nothing else (`SemanticImage::elaborator`), so a test's own modules,
/// mutations and controls cannot leak into another test. A module that does
/// not check panics with its rendered error, as each loop did.
pub fn library(modules: &[(&str, &str)]) -> heather_elab::Elaborator {
    use std::sync::{Mutex, OnceLock};
    static BUILT: OnceLock<Mutex<Vec<(Vec<u64>, heather_elab::SemanticImage)>>> = OnceLock::new();
    let keys = module_entry_keys(modules);
    // Held across the build, so parallel tests of one binary wait for the
    // first rather than all elaborating the same prefix at once.
    let mut built = BUILT
        .get_or_init(|| Mutex::new(Vec::new()))
        .lock()
        .unwrap_or_else(|p| p.into_inner());
    if let Some((_, image)) = built.iter().find(|(k, _)| *k == keys) {
        return image.elaborator();
    }
    let (sccs, is_acyclic, edges) = module_slice_sccs(modules);
    let (start_idx, mut e) = match built
        .iter()
        .filter(|(k, _)| can_reuse_prefix(&edges, k.len()) && keys.starts_with(k))
        .max_by_key(|(k, _)| k.len())
    {
        Some((k, image)) => (k.len(), image.elaborator()),
        None => (0, heather_elab::Elaborator::with_prelude().expect("prelude")),
    };
    if is_acyclic.iter().all(|&a| a) {
        for (name, src) in &modules[start_idx..] {
            if let Err(err) = e.elab_module_source(name, src) {
                panic!("{name} did not check:\n{}", err.render(src));
            }
        }
    } else {
        for scc in &sccs {
            if scc.iter().all(|&i| i < start_idx) {
                continue;
            }
            if scc.len() == 1 && !edges[scc[0]].contains(&scc[0]) {
                let (name, src) = modules[scc[0]];
                if let Err(err) = e.elab_module_source(name, src) {
                    panic!("{name} did not check:\n{}", err.render(src));
                }
            } else {
                let specs: Vec<(&str, &str)> = scc.iter().map(|&i| modules[i]).collect();
                if let Err((fail_pos, err)) = e.elab_cyclic_modules(&specs) {
                    let (name, src) = specs[fail_pos];
                    panic!("{name} did not check:\n{}", err.render(src));
                }
            }
        }
    }
    let image = e.semantic_image();
    let fork = image.elaborator();
    built.push((keys, image));
    fork
}

/// A 64-bit FNV-1a over an exact rendering of Ψ.
///
/// First-party on purpose: `crates/elab` has no dependencies, dev-deps
/// included (issues/dependency-policy.md), so a snapshot library is not
/// available and a `Hash` derive on the kernel types does not exist (and
/// `DefaultHasher` is explicitly not stable across releases). FNV-1a is ten
/// lines and stable by definition, which is all a golden value needs.
///
/// The rendering is [`heather_kernel::fmt::write_exact`], *not* `{:?}`: the
/// ordinary kernel `Debug` elides past 512 nodes, so two Ψs agreeing on a
/// prefix would hash alike — the exact opposite of what a golden hash is for.
/// It streams into the hasher, so nothing the size of the printed tree is
/// ever held in memory.
pub fn psi_hash(psi: &GlobalCtx) -> u64 {
    let mut h = Fnv1a::new();
    heather_kernel::fmt::write_exact(&mut h, psi).expect("Fnv1a never fails to write");
    h.0
}

pub struct Fnv1a(pub u64);

impl Fnv1a {
    pub fn new() -> Fnv1a {
        Fnv1a(0xcbf2_9ce4_8422_2325)
    }

    pub fn write(&mut self, bytes: &[u8]) {
        for b in bytes {
            self.0 ^= u64::from(*b);
            self.0 = self.0.wrapping_mul(0x100_0000_01b3);
        }
    }
}

impl Default for Fnv1a {
    fn default() -> Fnv1a {
        Fnv1a::new()
    }
}

/// So the hasher can *be* the format sink: `write_exact` streams UTF-8
/// fragments straight in, with no intermediate `String`.
impl std::fmt::Write for Fnv1a {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.write(s.as_bytes());
        Ok(())
    }
}

/// The `Bin` carrier and its lemmas, without a `datarepr` declaration: the
/// half [`BIN_REPR`] and [`BIN_CANON`] share. Two reprs of `Nat` cannot
/// coexist in one elaborator (v1 is one repr per spec type), so the shared
/// part is a macro and each repr concatenates its own declaration onto it —
/// a second copy of the carrier would drift from the obligations it is the
/// fixture for, which is the whole reason this file exists.
macro_rules! bin_base {
    () => {
        r#"
inductive Bin { BNil, B0(b: Bin), B1(b: Bin) }

fn double(n: Nat) -> Nat { match n { Zero => Zero, Succ(k) => Succ(Succ(double(k))) } }

// Little-endian bits, least significant first. `B0(BNil)` and `BNil` both
// denote zero: `abs` is not injective, and nothing requires it to be.
fn bin_abs(r: Bin) -> Nat {
    match r {
        BNil => Zero,
        B0(b) => double(bin_abs(b)),
        B1(b) => Succ(double(bin_abs(b))),
    }
}

fn bin_inv(r: Bin) -> Type { Zero = Zero }

fn binc(r: Bin) -> Bin {
    match r { BNil => B1(BNil), B0(b) => B1(b), B1(b) => B0(binc(b)) }
}

theorem cong_double({a: Nat}, {b: Nat}, p: a = b): double(a) = double(b) {
    j(p, λ y q => double(a) = double(y), refl)
}

// The commutation law for `Succ`'s image. The carry case is the only one with
// content: it is where `binc` recurses and where `double(Succ n)` has to
// unfold on the other side.
theorem bin_succ_abs(r: Bin): bin_abs(binc(r)) = Succ(bin_abs(r)) {
    match r { BNil => refl, B0(b) => refl, B1(b) => cong_double(bin_succ_abs(b)) }
}

// `bin_succ_abs` is the ONE law both reprs cite, as an applied clause
// (`Succ_abs := bin_succ_abs(a0)`, `issues/datarepr-law-clause-inv-binders.md`):
// a law's hypothesis is the repr's own `inv`, and `BinNat`'s equation-shaped
// one is not convertible with `BinMin`'s defaulted `True`, so as whole-Π
// values this fixture had to carry the same theorem twice, differing only in
// a binder neither body mentioned.

// `Nat`'s recursor, by hand: `match` is a form and not a global, so the
// anchor's statement needs a name. Definitionally the generated
// `BinNat_spec_rec`, which is what lets the hand-written law below discharge
// the generated obligation.
fn nat_rec_(B: Type, z: B, s: (a: Nat) -> (b: B) -> B, x: Nat) -> B {
    match x { Zero => z, Succ(k) => s(k, nat_rec_(B, z, s, k)) }
}

fn bin_of_nat(n: Nat) -> Bin { match n { Zero => BNil, Succ(m) => binc(bin_of_nat(m)) } }

theorem bin_roundtrip(m: Nat): bin_abs(bin_of_nat(m)) = m {
    match m {
        Zero => refl,
        Succ(k) => trans(bin_succ_abs(bin_of_nat(k)), Nat::cong_succ(bin_roundtrip(k))),
    }
}

// The anchor. Slow on purpose (§1.1): it goes through the spec value, which
// is exactly what the cost basis exists to bypass.
fn bin_fold(B: Type, s0: B, s1: (a0: Bin) -> (b0: B) -> B, r: Bin) -> B {
    nat_rec_(B, s0, λ m b => s1(bin_of_nat(m), b), bin_abs(r))
}

theorem natrec_cong(B: Type, z: B, s1: (a: Nat) -> (b: B) -> B,
                    s2: (a: Nat) -> (b: B) -> B,
                    h: (a: Nat) -> (b: B) -> s1(a, b) = s2(a, b), n: Nat):
    nat_rec_(B, z, s1, n) = nat_rec_(B, z, s2, n)
{
    match n {
        Zero => refl,
        Succ(k) => trans(
            j(natrec_cong(B, z, s1, s2, h, k),
              λ y q => s1(k, nat_rec_(B, z, s1, k)) = s1(k, y), refl),
            h(k, nat_rec_(B, z, s2, k))),
    }
}

theorem bin_fold_law(B: Type, s0: B, s1: (a0: Nat) -> (b0: B) -> B, r: Bin,
                     h: (Zero = Zero)):
    bin_fold(B, s0, λ a0 b0 => s1(bin_abs(a0), b0), r)
      = nat_rec_(B, s0, s1, bin_abs(r))
{
    natrec_cong(B, s0, λ m b => s1(bin_abs(bin_of_nat(m)), b), s1,
                λ a b =>
                    j(bin_roundtrip(a),
                      λ y q => s1(bin_abs(bin_of_nat(a)), b) = s1(y, b), refl),
                bin_abs(r))
}

theorem cong_bin_abs({a: Bin}, {b: Bin}, p: a = b): bin_abs(a) = bin_abs(b) {
    j(p, λ y q => bin_abs(a) = bin_abs(y), refl)
}
"#
    };
}

/// `Bin` as a repr of `Nat` — the v1 stretch of `docs/native/datarepr-design.md`
/// §5.1 item 4, and the one non-identity repr the suite has. Shared rather
/// than copied because `datarepr.rs` and `reprgen.rs` both pin it and a
/// private copy would drift from the obligations it is the fixture for.
///
/// Its `inv` is *written* and trivially true (`Zero = Zero`, an equation with
/// no content), which is what makes [`BIN_CANON`] worth having — and, since
/// `issues/true-prop-trivial-hypotheses.md`, what makes it the control that a
/// repr whose `inv` is written is untouched by the defaulted `inv`'s flip to
/// the prelude `True`. [`BIN_MIN`] is the flipped side.
pub const BIN_REPR: &str = concat!(
    bin_base!(),
    r#"
datarepr BinNat for Nat {
    R := Bin,
    abs := bin_abs,
    inv := bin_inv,
    mk Zero := BNil,
    mk Succ := binc,
    Succ_abs := bin_succ_abs(a0),
    fold := bin_fold,
    fold_law := bin_fold_law,
}
"#
);

/// The same carrier under a **canonical-form invariant** (design §1.2): `r` is
/// the representative `bin_of_nat` builds for its own value, which rules out
/// `Bin`'s leading zeros and makes `abs` injective on `inv`-satisfying values.
///
/// It exists for one reason: at a trivial `inv` every `inv` obligation in a
/// transfer is inhabited without looking at anything, and the machinery that
/// carries `inv` proofs around is untested. Here `Succ_inv` genuinely *consumes* its hypothesis, so
/// a transfer's `inv`-preservation lemma has content — the third lemma of the
/// repr-typed-result stage (§3.3, as-landed).
pub const BIN_CANON: &str = concat!(
    bin_base!(),
    r#"
// "`r` is canonical": the round-trip through the spec value returns `r`
// itself. `B0(BNil)` is not, `BNil` is.
fn bin_canon(r: Bin) -> Type { bin_of_nat(bin_abs(r)) = r }

theorem bin_succ_abs_canon(a0: Bin, h0: bin_canon(a0)):
    bin_abs(binc(a0)) = Succ(bin_abs(a0)) { bin_succ_abs(a0) }

// The closure law that needs its hypothesis: `binc` of a canonical value is
// canonical, *because* the argument was.
theorem bin_canon_succ(a0: Bin, h0: bin_canon(a0)): bin_canon(binc(a0)) {
    trans(j(bin_succ_abs(a0),
            λ y q => bin_of_nat(bin_abs(binc(a0))) = bin_of_nat(y), refl),
          j(h0, λ y q => binc(bin_of_nat(bin_abs(a0))) = binc(y), refl))
}

// The anchor law, restated under the stronger `inv` (which it does not use).
theorem bin_fold_law_canon(B: Type, s0: B, s1: (a0: Nat) -> (b0: B) -> B, r: Bin,
                           h: bin_canon(r)):
    bin_fold(B, s0, λ a0 b0 => s1(bin_abs(a0), b0), r)
      = nat_rec_(B, s0, s1, bin_abs(r))
{ bin_fold_law(B, s0, s1, r, refl) }

datarepr BinC for Nat {
    R := Bin,
    abs := bin_abs,
    inv := bin_canon,
    mk Zero := BNil,
    mk Succ := binc,
    Succ_abs := bin_succ_abs_canon,
    Succ_inv := bin_canon_succ,
    fold := bin_fold,
    fold_law := bin_fold_law_canon,
}
"#
);

/// The **minimal** repr the clause defaults make writable
/// (`issues/repr-fold-via-abs-default.md`): the carrier, `abs`, one `mk` per
/// constructor, and the one law that is not `refl`. `inv` defaults to `True`
/// and `fold` to the fold *through* `abs` — the shape [`BIN_REPR`] writes by
/// hand, generated instead, together with the embedding and the two lemmas its
/// anchor law rests on.
///
/// It shares [`bin_base`] with the other two, so the hand-written `bin_fold`
/// and `bin_of_nat` are in scope and unused here on purpose: what the fixture
/// pins is that the generated ones are *not* them.
pub const BIN_MIN: &str = concat!(
    bin_base!(),
    r#"
datarepr BinMin for Nat {
    R := Bin,
    abs := bin_abs,
    mk Zero := BNil,
    mk Succ := binc,
    Succ_abs := bin_succ_abs(a0),
}
"#
);

/// A repr of `Nat` whose `fold` recurses on the **carrier** — deliberately not
/// `spec_rec ∘ abs` — under a canonical-form `inv`.
///
/// It is the control point design §3.3's as-landed note 5 records as missing:
/// where `fold` is defined through `abs`, both sides of `fold_law` are
/// convertible for an algebra that ignores the spec child, so `refines_inv`'s
/// transport *direction* is unobservable and deleting its `sym` still checks.
/// Here the two sides are two different stuck terms, and the direction is real.
/// The canonical `inv` is the other half of what makes it observable: at
/// `inv = True` the transported motive is constant and any direction proves it.
pub const UNARY_CANON: &str = r#"
inductive Un { UZ, US(u: Un) }

fn nat_rec_(B: Type, z: B, s: (a: Nat) -> (b: B) -> B, x: Nat) -> B {
    match x { Zero => z, Succ(k) => s(k, nat_rec_(B, z, s, k)) }
}

fn un_abs(r: Un) -> Nat { match r { UZ => Zero, US(u) => Succ(un_abs(u)) } }
fn un_of_nat(n: Nat) -> Un { match n { Zero => UZ, Succ(m) => US(un_of_nat(m)) } }

// Every `Un` is canonical — `abs` is injective here — but the proposition is
// still about `r`, which is what `True` is not.
fn un_canon(r: Un) -> Type { un_of_nat(un_abs(r)) = r }

theorem un_canon_succ(a0: Un, h0: un_canon(a0)): un_canon(US(a0)) {
    j(h0, λ y q => US(un_of_nat(un_abs(a0))) = US(y), refl)
}

fn un_fold(B: Type, s0: B, s1: (a0: Un) -> (b0: B) -> B, r: Un) -> B {
    match r { UZ => s0, US(u) => s1(u, un_fold(B, s0, s1, u)) }
}

// The anchor law holds without the invariant, and the clause restates it under
// one: the recursive call would otherwise owe `un_canon` of the child, which
// only injectivity of `US` gives back.
theorem un_fold_law_free(B: Type, s0: B, s1: (a0: Nat) -> (b0: B) -> B, r: Un):
    un_fold(B, s0, λ a0 b0 => s1(un_abs(a0), b0), r)
      = nat_rec_(B, s0, s1, un_abs(r))
{
    match r {
        UZ => refl,
        US(u) => j(un_fold_law_free(B, s0, s1, u),
                   λ y q => s1(un_abs(u), un_fold(B, s0,
                                λ a0 b0 => s1(un_abs(a0), b0), u))
                              = s1(un_abs(u), y), refl),
    }
}

theorem un_fold_law(B: Type, s0: B, s1: (a0: Nat) -> (b0: B) -> B, r: Un, h: un_canon(r)):
    un_fold(B, s0, λ a0 b0 => s1(un_abs(a0), b0), r)
      = nat_rec_(B, s0, s1, un_abs(r))
{ un_fold_law_free(B, s0, s1, r) }

datarepr UnC for Nat {
    R := Un,
    abs := un_abs,
    inv := un_canon,
    mk Zero := UZ,
    mk Succ := US,
    Succ_inv := un_canon_succ,
    fold := un_fold,
    fold_law := un_fold_law,
}
"#;

/// `add` at `Bin`: the derived body out of the fold anchor, its certificate,
/// and the congruence the via-derived route needs. Appended to
/// [`BIN_REPR`], never used alone.
pub const BIN_ADD: &str = r#"
fn add(a: Nat, b: Nat) -> Nat { match b { Zero => a, Succ(k) => Succ(add(a, k)) } }

fn bin_add_derived(ra: Bin, rb: Bin) -> Bin {
    bin_fold(Bin, ra, λ t acc => binc(acc), rb)
}

// `binc` iterated `n` times commutes with `abs` into `add`. The only
// induction the cost basis needs here.
theorem bin_iter_abs(ra: Bin, n: Nat):
    bin_abs(nat_rec_(Bin, ra, λ a b => binc(b), n))
      = add(bin_abs(ra), n)
{
    match n {
        Zero => refl,
        Succ(k) => trans(
            bin_succ_abs(nat_rec_(Bin, ra, λ a b => binc(b), k)),
            Nat::cong_succ(bin_iter_abs(ra, k))),
    }
}

theorem bin_add_derived_refines(ra: Bin, rb: Bin, h0: (Zero = Zero), h1: (Zero = Zero)):
    bin_abs(bin_add_derived(ra, rb)) = add(bin_abs(ra), bin_abs(rb))
{ bin_iter_abs(ra, bin_abs(rb)) }

theorem bin_add_derived_inv(ra: Bin, rb: Bin, h0: (Zero = Zero), h1: (Zero = Zero)):
    bin_inv(bin_add_derived(ra, rb)) { refl }

"#;
