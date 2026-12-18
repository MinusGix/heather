//! `compile-x86`: a word function and the word functions it calls, compiled
//! by the verified lowering. The certificate is checked before any output
//! is published. Full-width word exports also connect their System V calls
//! to the exact published bytes and label offsets.
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::{Arc, Mutex};

use heather_cache::module_image::ImageFreshness;
use heather_elab::{Elaborator, LintProfile, SemanticImage};
use heather_cli::{loader, semantic::{SemanticSession, SessionSnapshot, SharedDeltaCache}};

mod allocator;
pub(crate) mod answers;
mod elf;
pub(crate) mod emission;
pub(crate) mod labels;
pub(crate) mod lowered;
mod parts;
pub(crate) mod routine;
mod support;
pub(crate) mod verified;

/// An immutable, `Send + Sync` snapshot of an `Elaborator` + `SemanticSession`
/// after loading an ordered prefix of `(module_name, sha256(src))` modules.
pub(crate) struct NativeWorldSnapshot {
    pub(crate) cyclic: Option<Box<CyclicPrefix>>,
    pub(crate) cache_scope: Option<PathBuf>,
    pub(crate) freshness: ImageFreshness,
    pub(crate) modules: Vec<(String, [u8; 32])>,
    pub(crate) image: Arc<SemanticImage>,
    pub(crate) session: SessionSnapshot,
    pub(crate) warnings: Vec<(usize, Vec<heather_elab::Warning>)>,
}

// The checked dependencies and their replay identities travel together.
// No pointer memo, generator state or request-specific gate survives.
pub(crate) struct CyclicPrefix {
    bindings: heather_cache::decl_cache::PsiHashIndex,
    environment: Option<heather_cache::sha256::Sha256>,
}

/// Two-tier bounded LRU cache of resident native module-world prefix snapshots
/// shared across concurrent `compile-x86`, `reflect`, and `write-elf` requests
/// in the daemon.
///
/// Keeping shared base and dependency-closure prefixes (`SUPPORT`,
/// `WRITE_ELF_IMPORTS`, `SUPPORT + runtime`, `SUPPORT + runtime_file`) in their
/// own pinned tier prevents leaf modules from evicting shared ~100–140 module
/// worlds while capping total RAM to at most 4 base + 2 full snapshots.
pub(crate) struct NativeWorldCache {
    bases: Vec<Arc<NativeWorldSnapshot>>,
    fulls: Vec<Arc<NativeWorldSnapshot>>,
    max_bases: usize,
    max_fulls: usize,
}

impl Default for NativeWorldCache {
    fn default() -> Self {
        Self::with_limits(4, 4)
    }
}

impl NativeWorldCache {
    pub(crate) fn with_limits(max_bases: usize, max_fulls: usize) -> Self {
        Self {
            bases: Vec::new(),
            fulls: Vec::new(),
            max_bases: max_bases.max(1),
            max_fulls: max_fulls.max(1),
        }
    }

    pub(crate) fn stats(&self) -> (usize, usize, usize, usize) {
        let mut states = 0usize;
        let mut deltas = 0usize;
        for s in self.bases.iter().chain(self.fulls.iter()) {
            let (st, dl) = s.session.held();
            states += st;
            deltas += dl;
        }
        (self.bases.len(), self.fulls.len(), states, deltas)
    }

    fn matches(
        s: &NativeWorldSnapshot,
        cache_scope: &Option<PathBuf>,
        freshness: ImageFreshness,
        wanted: &[(String, [u8; 32])],
    ) -> bool {
        let freshness_ok = s.freshness == freshness
            || (freshness == ImageFreshness::AcceptStale && s.freshness == ImageFreshness::Exact);
        &s.cache_scope == cache_scope
            && freshness_ok
            && s.modules.len() <= wanted.len()
            && s.modules.as_slice() == &wanted[..s.modules.len()]
    }

    pub(crate) fn find_longest_prefix(
        &mut self,
        cache_scope: &Option<PathBuf>,
        freshness: ImageFreshness,
        wanted: &[(String, [u8; 32])],
    ) -> Option<(usize, Arc<NativeWorldSnapshot>)> {
        let best_full = self
            .fulls
            .iter()
            .enumerate()
            .filter(|(_, s)| Self::matches(s, cache_scope, freshness, wanted))
            .max_by_key(|(_, s)| s.modules.len())
            .map(|(i, s)| (i, s.modules.len()));
        let best_base = self
            .bases
            .iter()
            .enumerate()
            .filter(|(_, s)| Self::matches(s, cache_scope, freshness, wanted))
            .max_by_key(|(_, s)| s.modules.len())
            .map(|(i, s)| (i, s.modules.len()));

        match (best_full, best_base) {
            (Some((fi, flen)), Some((_, blen))) if flen >= blen => {
                let moved = self.fulls.remove(fi);
                let snap = Arc::clone(&moved);
                self.fulls.push(moved);
                Some((flen, snap))
            }
            (Some((fi, flen)), None) => {
                let moved = self.fulls.remove(fi);
                let snap = Arc::clone(&moved);
                self.fulls.push(moved);
                Some((flen, snap))
            }
            (_, Some((bi, blen))) => {
                let moved = self.bases.remove(bi);
                let snap = Arc::clone(&moved);
                self.bases.push(moved);
                Some((blen, snap))
            }
            (None, None) => None,
        }
    }

    fn insert_into(tier: &mut Vec<Arc<NativeWorldSnapshot>>, cap: usize, snap: NativeWorldSnapshot) {
        if let Some(pos) = tier.iter().position(|s| {
            s.cache_scope == snap.cache_scope
                && s.freshness == snap.freshness
                && s.modules == snap.modules
        }) {
            tier.remove(pos);
        }
        while tier.len() >= cap {
            tier.remove(0);
        }
        tier.push(Arc::new(snap));
    }

    pub(crate) fn insert_base(&mut self, snap: NativeWorldSnapshot) {
        Self::insert_into(&mut self.bases, self.max_bases, snap);
    }

    pub(crate) fn insert_full(&mut self, snap: NativeWorldSnapshot) {
        Self::insert_into(&mut self.fulls, self.max_fulls, snap);
    }

    pub(crate) fn invalidate_scope(&mut self, cache_scope: &Option<PathBuf>) {
        self.bases.retain(|s| &s.cache_scope != cache_scope);
        self.fulls.retain(|s| &s.cache_scope != cache_scope);
    }

    pub(crate) fn clear(&mut self) {
        self.fulls.clear();
        self.bases.clear();
    }

    /// Evict older resident snapshots under memory pressure while keeping the
    /// shared base prefixes (`SUPPORT`, `WRITE_ELF_IMPORTS`, `OWNED_IMPORTS`)
    /// hot (or clearing fulls when `aggressive` is set).
    pub(crate) fn trim_for_memory_pressure(&mut self, aggressive: bool) {
        let keep_fulls = if aggressive { 0 } else { 2.min(self.max_fulls) };
        let keep_bases = if aggressive { 1 } else { 3.min(self.max_bases) };
        if self.fulls.len() > keep_fulls {
            let drain = self.fulls.len() - keep_fulls;
            self.fulls.drain(0..drain);
        }
        if self.bases.len() > keep_bases {
            let drain = self.bases.len() - keep_bases;
            self.bases.drain(0..drain);
        }
    }
}

/// Callbacks and shared resident state supplied by `daemon.rs` when serving
/// `compile-x86` or `write-elf` inside the resident daemon.
pub(crate) struct NativeDaemonCtx<'a> {
    pub(crate) prelude_image: &'a Arc<SemanticImage>,
    pub(crate) scan_cache: &'a Mutex<loader::ResidentScanCache>,
    pub(crate) worlds: &'a Mutex<NativeWorldCache>,
    pub(crate) base_lock: &'a Mutex<()>,
    pub(crate) open_cache: &'a dyn Fn(&Path, &mut dyn std::io::Write) -> (PathBuf, Arc<heather_cache::Cache>),
    pub(crate) save_cache: &'a dyn Fn(&Path, &Path, &heather_cache::Cache, &mut dyn std::io::Write),
    pub(crate) in_process_cache: &'a heather_cache::Cache,
    pub(crate) shared_deltas: &'a Arc<SharedDeltaCache>,
}

pub(crate) fn resolve_in(cwd: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        cwd.join(path)
    }
}

/// Load `modules` (with precomputed `(name, sha256)` keys) into `(elab, session)`
/// using the daemon's `NativeWorldCache` when running resident, taking a
/// single-flight lock around the shared `0..base_len` prefix (`SUPPORT` or
/// `WRITE_ELF_IMPORTS`) and saving snapshots at `base_len` and `modules.len()`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn load_prefix_and_modules(
    daemon: Option<&NativeDaemonCtx<'_>>,
    cache_dir: Option<&Path>,
    cache_scope: &Option<PathBuf>,
    freshness: ImageFreshness,
    kernel_workers: Option<usize>,
    gate: Arc<dyn heather_elab::gate::KernelGate>,
    modules: &[(loader::Module, LintProfile, bool)],
    keys: &[(String, [u8; 32])],
    base_len: usize,
    err: &mut dyn std::io::Write,
) -> Result<(Elaborator, SemanticSession), String> {
    let width = kernel_workers
        .or_else(heather_elab::kernel_workers_from_env)
        .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS);
    let thm_width = heather_elab::theorem_workers_from_env()
        .or(kernel_workers)
        .or_else(heather_elab::kernel_workers_from_env)
        .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS);

    let make_fresh = |d: Option<&NativeDaemonCtx<'_>>| -> Result<(Elaborator, SemanticSession), String> {
        let mut elab = match d {
            Some(ctx) => ctx.prelude_image.elaborator(),
            None => Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?,
        };
        elab.set_kernel_workers(width);
        elab.set_theorem_workers(thm_width);
        elab.set_gate(Arc::clone(&gate));
        let mut session = SemanticSession::new(cache_dir.map(Path::to_path_buf)).with_freshness(freshness);
        if let Some(ctx) = d {
            session = session.with_shared_deltas(Arc::clone(ctx.shared_deltas));
        }
        Ok((elab, session))
    };

    let restore = |snap: &NativeWorldSnapshot| -> (Elaborator, SemanticSession) {
        let mut elab = snap.image.elaborator();
        elab.set_kernel_workers(width);
        elab.set_theorem_workers(thm_width);
        elab.set_gate(Arc::clone(&gate));
        let mut session = SemanticSession::from_snapshot(
            &snap.session,
            cache_dir.map(Path::to_path_buf),
            freshness,
        );
        if let Some(ctx) = daemon {
            session = session.with_shared_deltas(Arc::clone(ctx.shared_deltas));
        }
        (elab, session)
    };

    let check_range = |elab: &mut Elaborator,
                       session: &mut SemanticSession,
                       range: std::ops::Range<usize>,
                       warnings: &mut Vec<(usize, Vec<heather_elab::Warning>)>,
                       err: &mut dyn std::io::Write|
     -> Result<(), String> {
        let mut checked = 0usize;
        for idx in range {
            let (module, profile, is_bundled) = &modules[idx];
            let _timing = crate::daemon::import_phase("module", &module.name);
            let warns = if *is_bundled {
                check_module_to_warnings(elab, session, module, *profile, err)?
            } else {
                check_file_to_warnings(elab, session, module, *profile, err)?
            };
            if !warns.is_empty() {
                warnings.push((idx, warns));
            }
            checked += 1;
            if checked % 8 == 0 {
                session.trim_states(6, false);
            }
        }
        session.trim_states(4, false);
        Ok(())
    };

    let Some(d) = daemon else {
        let (mut elab, mut session) = make_fresh(None)?;
        let mod_refs: Vec<&loader::Module> = modules.iter().map(|(m, _, _)| m).collect();
        session.expect_modules(&mod_refs);
        let mut warnings = Vec::new();
        let mut warmed_parallel = false;
        let can_warm_parallel = cache_dir.is_some()
            && freshness == ImageFreshness::Exact
            && !modules.iter().any(|(_, _, is_bundled)| *is_bundled);
        for idx in 0..modules.len() {
            let (module, profile, is_bundled) = &modules[idx];
            let _timing = crate::daemon::import_phase("module", &module.name);
            let hits_before = session.hits();
            let warns = if *is_bundled {
                check_module_to_warnings(&mut elab, &mut session, module, *profile, err)?
            } else {
                check_file_to_warnings(&mut elab, &mut session, module, *profile, err)?
            };
            if !warns.is_empty() {
                warnings.push((idx, warns));
            }
            if (idx + 1) % 8 == 0 {
                session.trim_states(6, false);
            }
            // On a cold or partially warm store, once the first dependency misses,
            // pre-build remaining unbuilt modules in parallel across CPU workers
            // so cold `compile-owned` / `write-elf` does not crawl serially.
            if can_warm_parallel
                && !warmed_parallel
                && session.hits() == hits_before
                && idx + 2 < modules.len()
                && let Some(dir) = cache_dir
            {
                warmed_parallel = true;
                session.trim_states(0, true);
                parallel_warm_modules(dir, freshness, width, &gate, modules);
            }
        }
        session.trim_states(4, false);
        return Ok((elab, session));
    };

    let mut best = d.worlds.lock().unwrap().find_longest_prefix(cache_scope, freshness, keys);
    let mut prefix_len = best.as_ref().map_or(0, |(len, _)| *len);
    let mut snap_warnings: Vec<(usize, Vec<heather_elab::Warning>)> =
        best.as_ref().map_or_else(Vec::new, |(_, snap)| snap.warnings.clone());
    let deps_len = modules.len().saturating_sub(1);

    let (mut elab, mut session) = if prefix_len < base_len {
        // Single-flight build for the shared base prefix (`SUPPORT` or `WRITE_ELF_IMPORTS`)
        // so concurrent cold requests don't duplicate decoding 97–140 library modules.
        let _guard = d.base_lock.lock().unwrap();
        best = d.worlds.lock().unwrap().find_longest_prefix(cache_scope, freshness, keys);
        prefix_len = best.as_ref().map_or(0, |(len, _)| *len);
        snap_warnings = best.as_ref().map_or_else(Vec::new, |(_, snap)| snap.warnings.clone());
        if prefix_len < base_len {
            let (mut elab, mut session) = match &best {
                Some((_, snap)) => restore(snap),
                None => make_fresh(Some(d))?,
            };
            check_range(&mut elab, &mut session, prefix_len..base_len, &mut snap_warnings, err)?;
            let base_snap = NativeWorldSnapshot {
                cyclic: None,
                cache_scope: cache_scope.clone(),
                freshness,
                modules: keys[..base_len].to_vec(),
                image: Arc::new(elab.semantic_image()),
                session: session.snapshot_compact(3, false),
                warnings: snap_warnings.clone(),
            };
            d.worlds.lock().unwrap().insert_base(base_snap);
            prefix_len = base_len;
            (elab, session)
        } else {
            match &best {
                Some((_, snap)) => restore(snap),
                None => make_fresh(Some(d))?,
            }
        }
    } else {
        match &best {
            Some((_, snap)) => restore(snap),
            None => make_fresh(Some(d))?,
        }
    };

    // Cache the leaf module's shared dependency closure (`0..modules.len() - 1`,
    // e.g. `SUPPORT + runtime` across all `examples/x86-native/*.hthr` files)
    // in the base tier so sibling files skip re-loading ~17 runtime modules.
    if deps_len > base_len && prefix_len < deps_len {
        check_range(&mut elab, &mut session, prefix_len..deps_len, &mut snap_warnings, err)?;
        let deps_snap = NativeWorldSnapshot {
            cyclic: None,
            cache_scope: cache_scope.clone(),
            freshness,
            modules: keys[..deps_len].to_vec(),
            image: Arc::new(elab.semantic_image()),
            session: session.snapshot_compact(3, false),
            warnings: snap_warnings.clone(),
        };
        d.worlds.lock().unwrap().insert_base(deps_snap);
        prefix_len = deps_len;
    }

    if prefix_len < modules.len() {
        check_range(&mut elab, &mut session, prefix_len..modules.len(), &mut snap_warnings, err)?;
        let full_snap = NativeWorldSnapshot {
            cyclic: None,
            cache_scope: cache_scope.clone(),
            freshness,
            modules: keys.to_vec(),
            image: Arc::new(elab.semantic_image()),
            session: session.snapshot_compact(2, false),
            warnings: snap_warnings,
        };
        d.worlds.lock().unwrap().insert_full(full_snap);
    }
    Ok((elab, session))
}

/// Load support before the client. Cycles also need the graph for SCC replay.
pub(crate) fn load_with_support(
    daemon: Option<&NativeDaemonCtx<'_>>,
    source: &Path,
    search: &[PathBuf],
    imports: &[&str],
) -> Result<(Vec<loader::Module>, Vec<[u8; 32]>, usize, Option<loader::CyclicGraph>), String> {
    if let Some(ctx) = daemon {
        return loader::load_resident_with_support(source, search, imports, &mut ctx.scan_cache.lock().unwrap())
            .map_err(|e| e.msg);
    }
    match loader::load_extra_then_cached(source, search, imports, None) {
        Ok((s, h, b)) => Ok((s, h, b, None)),
        Err(e) if e.code() == "load/import-cycle" => {
            let (cg, h) = loader::load_extra_then_cyclic(source, search, imports).map_err(|e| e.msg)?;
            let s = cg.graph.modules.clone();
            Ok((s, h, 0, Some(cg)))
        }
        Err(e) => Err(e.msg),
    }
}

/// Load a cyclic closure (containing e.g. `ordered_field <-> linarith`) into an
/// `Elaborator`, replaying the maximal acyclic prefix via `SemanticSession` and
/// elaborating/replaying the remaining SCCs via `DeclRecordCache`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn load_cyclic_modules(
    daemon: Option<&NativeDaemonCtx<'_>>,
    cache_dir: Option<&Path>,
    freshness: ImageFreshness,
    kernel_workers: Option<usize>,
    gate: Arc<dyn heather_elab::gate::KernelGate>,
    cyclic: &loader::CyclicGraph,
    stdlib_dir: Option<&Path>,
    err: &mut dyn std::io::Write,
) -> Result<Elaborator, String> {
    let width = kernel_workers
        .or_else(heather_elab::kernel_workers_from_env)
        .unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS);
    let thm_width = heather_elab::theorem_workers_from_env()
        .or(kernel_workers)
        .or_else(heather_elab::kernel_workers_from_env)
        .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS);
    let mut elab = match daemon {
        Some(ctx) => ctx.prelude_image.elaborator(),
        None => Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?,
    };
    elab.set_kernel_workers(width);
    elab.set_theorem_workers(thm_width);
    elab.set_gate(Arc::clone(&gate));

    check_cyclic_modules(elab, daemon, cache_dir, freshness, cyclic, stdlib_dir, err)
}

// The resident prefix must follow the actual load order. The acyclic
// modules form one batch (their import plan is computed together), then
// each SCC is indivisible. NUL tags keep these keys disjoint from the
// ordinary per-module snapshots, which carry a resumable SemanticSession.
fn native_batch_key(
    graph: &loader::Graph,
    profiles: &[LintProfile],
    sources: &[[u8; 32]],
    batch: &[usize],
) -> [u8; 32] {
    let mut edges = heather_cache::sha256::Sha256::new();
    for &i in batch {
        // Indices can move when a sibling has other imports.
        edges.update(&(graph.imports[i].len() as u64).to_le_bytes());
        for &d in &graph.imports[i] {
            let dep = &graph.modules[d].name;
            edges.update(&(dep.len() as u64).to_le_bytes());
            edges.update(dep.as_bytes());
        }
    }
    let specs = batch.iter().map(|&i| (graph.modules[i].name.as_str(), sources[i], profiles[i]));
    heather_cache::decl_cache::SccCacheKey::compute_hashed(specs, &edges.finish(), false, false).0
}

// Compiler support and the user's source share an elaborator. Only the
// ordered import closure of an SCC is visible to its generators, including
// qualified paths and implicit common (both recorded by the loader).
// Hash *all* those sources: a generator can inspect a definition without
// retaining any reference to it in its output. Dep slots alone would miss
// that edit. Keep the actual order and SCC boundaries for registrations.
fn native_scc_keys(
    graph: &loader::Graph,
    acyclic: &[usize],
    suffix: &[&[usize]],
    batches: &[[u8; 32]],
    skip: usize,
    batch_key: impl Fn(&[usize]) -> [u8; 32],
) -> Vec<heather_cache::decl_cache::SccCacheKey> {
    use heather_cache::{decl_cache::SccCacheKey, sha256::Sha256};

    let prefix: Vec<_> = acyclic.iter().map(|&i| batch_key(&[i])).collect();
    let mut seen = vec![false; graph.modules.len()];
    let mut pending = Vec::new();
    suffix.iter().enumerate().skip(skip).map(|(pos, scc)| {
        seen.fill(false);
        pending.extend_from_slice(scc);
        while let Some(i) = pending.pop() {
            if !seen[i] {
                seen[i] = true;
                pending.extend_from_slice(&graph.imports[i]);
            }
        }
        let mut h = Sha256::new();
        h.update(b"heather/native-scc/1\0");
        for (&i, digest) in acyclic.iter().zip(&prefix) {
            if seen[i] {
                h.update(&[0]);
                h.update(digest);
            }
        }
        for (members, digest) in suffix[..=pos].iter().zip(batches) {
            if seen[members[0]] {
                h.update(&[1]);
                h.update(digest);
            }
        }
        SccCacheKey(h.finish())
    }).collect()
}

fn check_cyclic_modules(
    mut elab: Elaborator,
    daemon: Option<&NativeDaemonCtx<'_>>,
    cache_dir: Option<&Path>,
    freshness: ImageFreshness,
    cyclic: &loader::CyclicGraph,
    stdlib_dir: Option<&Path>,
    err: &mut dyn std::io::Write,
) -> Result<Elaborator, String> {
    let lint_profiles: Vec<LintProfile> = cyclic
        .graph
        .modules
        .iter()
        .map(|m| m.lint_profile_with(stdlib_dir))
        .collect();
    let (is_acyclic, acyclic_order) = heather_cli::semantic::cyclic_acyclic_prefix(cyclic);
    let suffix: Vec<_> = cyclic.sccs.iter()
        .filter(|scc| scc.len() != 1 || !is_acyclic[scc[0]])
        .map(Vec::as_slice)
        .collect();
    let hashes = cache_dir.map(|_| {
        let files = daemon.map(|ctx| ctx.scan_cache.lock().unwrap());
        cyclic.graph.modules.iter().map(|m| match &files {
            Some(cache) => cache.source_hash(m),
            None => heather_cache::sha256::sha256(m.src.as_bytes()),
        }).collect::<Vec<_>>()
    }).unwrap_or_default();
    let batch_key = |indices: &[usize]| native_batch_key(&cyclic.graph, &lint_profiles, &hashes, indices);
    let mut batches = Vec::new();
    let prefix = cache_dir.map(|_| {
        batches.extend(suffix.iter().map(|scc| batch_key(scc)));
        batch_key(&acyclic_order)
    });
    let resident = daemon.zip(cache_dir).zip(prefix)
        .filter(|_| std::env::var_os("HEATHER_KERNEL_SELF_CHECKS").is_none())
        .map(|((ctx, dir), prefix)| {
            let scope = Some(dir.canonicalize().unwrap_or_else(|_| dir.to_path_buf()));
            let keys: Vec<_> = std::iter::once(("\0prefix".into(), prefix))
                .chain(batches.iter().map(|&hash| ("\0scc".into(), hash)))
                .collect();
            (ctx, scope, keys)
        });
    let lookup = || resident.as_ref().and_then(|(ctx, scope, keys)| {
        ctx.worlds.lock().unwrap().find_longest_prefix(scope, freshness, keys)
    });
    let mut hit = lookup();
    // Only a missing shared prefix needs a builder. A concurrent request
    // can restore the published base even while the first leaf is checking.
    let mut building = None;
    if let Some((ctx, _, _)) = &resident
        && hit.as_ref().is_none_or(|(len, _)| *len < suffix.len())
    {
        building = Some(ctx.base_lock.lock().unwrap());
        hit = lookup();
    }
    let mut loaded = 0;
    let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new_lazy();
    let mut environment = None;
    if let Some((len, snap)) = hit {
        let _timing = crate::daemon::phase("resident-restore");
        elab.return_to(&snap.image);
        if len == 1 + suffix.len() {
            return Ok(elab);
        }
        loaded = len;
        if let Some(prefix) = &snap.cyclic {
            psi_index = prefix.bindings.snapshot();
            environment = prefix.environment.clone();
        }
        if len >= suffix.len() {
            drop(building.take());
        }
    }
    // Remember the dependency closure for sibling files, and the complete
    // world for the next export from this same file. Both use the existing
    // bounded tiers and store invalidation. No session survives the batch.
    let remember = |elab: &Elaborator, len: usize, index: &heather_cache::decl_cache::PsiHashIndex,
                    environment: &Option<heather_cache::sha256::Sha256>| {
        if let Some((ctx, scope, keys)) = &resident {
            let snap = NativeWorldSnapshot {
                cyclic: (len < keys.len()).then(|| Box::new(CyclicPrefix {
                    bindings: index.snapshot(),
                    environment: environment.clone(),
                })),
                cache_scope: scope.clone(),
                freshness,
                modules: keys[..len].to_vec(),
                image: Arc::new(elab.semantic_image()),
                session: SemanticSession::new(None).snapshot_compact(0, true),
                warnings: Vec::new(),
            };
            let mut worlds = ctx.worlds.lock().unwrap();
            if len == keys.len() {
                worlds.insert_full(snap);
            } else {
                worlds.insert_base(snap);
            }
        }
    };

    if loaded == 0 && !acyclic_order.is_empty() {
        let mut session = SemanticSession::new(cache_dir.map(Path::to_path_buf)).with_freshness(freshness);
        if let Some(ctx) = daemon {
            session = session.with_shared_deltas(Arc::clone(ctx.shared_deltas));
        }
        let common_pos = acyclic_order
            .iter()
            .position(|&i| cyclic.graph.modules[i].name == heather_elab::COMMON_MODULE);
        let acyclic_pos: std::collections::HashMap<usize, usize> = acyclic_order
            .iter()
            .enumerate()
            .map(|(pos, &i)| (i, pos))
            .collect();
        let acyclic_imports: Vec<Vec<String>> = acyclic_order
            .iter()
            .enumerate()
            .map(|(pos, &i)| {
                let m = &cyclic.graph.modules[i];
                let mut imps: Vec<String> = cyclic.graph.imports[i]
                    .iter()
                    .filter(|&&d| acyclic_pos.get(&d).is_some_and(|&dp| dp < pos))
                    .map(|&d| cyclic.graph.modules[d].name.clone())
                    .collect();
                let common = heather_elab::COMMON_MODULE;
                if common_pos.is_some_and(|c| c < pos)
                    && m.name != common
                    && !imps.iter().any(|d| d == common)
                {
                    imps.push(common.to_string());
                }
                imps
            })
            .collect();
        session.expect_load(
            acyclic_order
                .iter()
                .zip(&acyclic_imports)
                .map(|(&i, imps)| (cyclic.graph.modules[i].name.as_str(), imps.as_slice())),
        );
        for (pos, &i) in acyclic_order.iter().enumerate() {
            let m = &cyclic.graph.modules[i];
            let _timing = crate::daemon::import_phase("module", &m.name);
            let outcome = session.check_with_imports(&mut elab, m, lint_profiles[i], Some(&acyclic_imports[pos]));
            if !outcome.errors.is_empty() {
                let shown = m.path.display().to_string();
                for e in &outcome.errors {
                    let _ = writeln!(err, "{}", e.render_snippet(&m.src, &shown));
                }
                return Err(format!("{shown}: failed to check"));
            }
            if pos % 8 == 7 {
                session.trim_states(6, false);
            }
        }
        session.trim_states(4, false);
    }

    let decl_cache = cache_dir.map(heather_cache::decl_cache::DeclRecordCache::new);
    let skip = loaded.saturating_sub(1);
    let keys = decl_cache.as_ref()
        .map(|_| native_scc_keys(&cyclic.graph, &acyclic_order, &suffix, &batches, skip, batch_key));
    // Exact, candidate and fresh loads of the same group must contribute
    // the same bytes to the next key. Pre-index snapshots can contribute
    // their stronger full source key until refreshed.
    let extend = |env: &mut Option<heather_cache::sha256::Sha256>, digest: Option<[u8; 32]>, exact: [u8; 32]| {
        if let Some(h) = env {
            h.update(&[u8::from(digest.is_some())]);
            h.update(&digest.unwrap_or(exact));
        }
    };
    // On a transitive source miss, a second index can find a complete
    // candidate for ordinary declarations. Cover the whole ordered
    // prefix, even unrelated support modules. Exact hits need no new
    // projection. A dependency snapshot carries this digest across edits.
    if let Some(prefix) = prefix && loaded == 0 {
        let mut h = heather_cache::sha256::Sha256::new();
        h.update(b"heather/native-environment/3\0");
        h.update(&prefix);
        environment = Some(h);
    }
    for (pos, &scc) in suffix.iter().enumerate().skip(skip) {
        let _timing = crate::daemon::import_phase("scc", &cyclic.graph.modules[scc[0]].name);
        let prefix_len = pos + 1;
        if prefix_len == suffix.len() && loaded < prefix_len {
            remember(&elab, prefix_len, &psi_index, &environment);
            drop(building.take());
        }
        let specs: Vec<(&str, &str, LintProfile)> = scc
            .iter()
            .map(|&i| {
                let m = &cyclic.graph.modules[i];
                (m.name.as_str(), m.src.as_str(), lint_profiles[i])
            })
            .collect();
        if let (Some(dcache), Some(keys)) = (&decl_cache, &keys) {
            use heather_cache::decl_cache::{SccCacheKey, SccId};
            let exact_key = keys[pos - skip];
            if let Some(digest) = dcache.try_replay_exact(exact_key, freshness, &mut elab, &mut psi_index)
            {
                extend(&mut environment, digest, exact_key.0);
                continue;
            }
            let candidate = environment.as_ref().map(|env| {
                let mut key = env.clone();
                key.update(&[2]);
                key.update(&batches[pos]);
                SccCacheKey(key.finish())
            });
            // This key never authorizes a binding. The complete dependency
            // map, sealed openings, event preflight and kernel gate are the
            // same as on the exact path. A mismatch rolls the group back.
            if let Some(key) = candidate
                && let Some(digest) = dcache.try_replay_exact(key, freshness, &mut elab, &mut psi_index)
            {
                extend(&mut environment, digest, exact_key.0);
                continue;
            }
            let scc_id = SccId::compute(&specs);
            let prev_bundle = dcache.load_latest(scc_id, freshness);
            // Consult pre-closure snapshots only on upgrade. Rehashing
            // the full world once per miss is quadratic on an edit.
            if loaded == 0 && prev_bundle.as_ref().is_none_or(|bundle| bundle.environment.is_none()) {
                let upstream = psi_index.world_digest(&elab);
                let old = SccCacheKey::compute(&specs, &upstream, false, false);
                if let Some(digest) = dcache.try_replay_exact(old, freshness, &mut elab, &mut psi_index)
                {
                    extend(&mut environment, digest, exact_key.0);
                    let _ = std::fs::hard_link(dcache.exact_path(old), dcache.exact_path(exact_key));
                    continue;
                }
            }
            let _elab = crate::daemon::import_phase("scc-elab", specs[0].0);
            let res = match &prev_bundle {
                Some(prev) => {
                    let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::new(prev, &mut psi_index);
                    elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                }
                None => elab.elab_cyclic_modules_cached(&specs, None, true),
            };
            match res {
                Ok(outcome) => {
                    elab.take_omega_reports();
                    let digest = environment.as_ref().map(|_| heather_cache::sha256::sha256(
                        &heather_elab::encode_replay_environment(&outcome.scopes, &outcome.reexport_aliases, &outcome.records),
                    ));
                    extend(&mut environment, digest, exact_key.0);
                    // A tactic may return a literal with no reference to a
                    // private definition it inspected. Keep these groups on
                    // the declaration path too. Ignore comments and strings.
                    let candidate = candidate.filter(|_| !outcome.has_dynamic_items && specs.iter().all(|(_, src, _)| {
                        !src.contains("by") || heather_syntax::lexer::lex(src).is_ok_and(|tokens|
                            !tokens.iter().any(|t| matches!(&t.kind, heather_syntax::lexer::TokKind::Ident(n) if n == "by")))
                    }));
                    let _ = dcache.save_with_candidate(exact_key, scc_id, &outcome, &elab, &mut psi_index,
                        digest.map(|hash| (hash, candidate)));
                }
                Err((fail_pos, e)) => {
                    let m = &cyclic.graph.modules[scc[fail_pos]];
                    let shown = m.path.display().to_string();
                    let _ = writeln!(err, "{}", e.render_snippet(&m.src, &shown));
                    return Err(format!("{shown}: failed to check"));
                }
            }
        } else {
            let pairs: Vec<(&str, &str)> = specs.iter().map(|&(n, s, _)| (n, s)).collect();
            if let Err((fail_pos, e)) = elab.elab_cyclic_modules(&pairs) {
                let m = &cyclic.graph.modules[scc[fail_pos]];
                let shown = m.path.display().to_string();
                let _ = writeln!(err, "{}", e.render_snippet(&m.src, &shown));
                return Err(format!("{shown}: failed to check"));
            }
            let _ = elab.take_warnings();
        }
    }
    if loaded < 1 + suffix.len() {
        remember(&elab, 1 + suffix.len(), &psi_index, &environment);
    }
    Ok(elab)
}

/// Best-effort in-process parallel pre-warm of unbuilt modules into `cache_dir`
/// when `load_prefix_and_modules` runs outside the daemon on a cold store.
/// Any module error simply ends the pre-warm early so the caller's serial pass
/// reports the exact diagnostic in deterministic order.
fn parallel_warm_modules(
    cache_dir: &Path,
    freshness: ImageFreshness,
    total_budget: usize,
    gate: &Arc<dyn heather_elab::gate::KernelGate>,
    modules: &[(loader::Module, LintProfile, bool)],
) {
    let cpus = std::thread::available_parallelism().map_or(1, usize::from);
    let max_workers = (cpus / 2).min(3);
    if max_workers < 2 || modules.len() < 3 {
        return;
    }
    let Ok(mut elab) = Elaborator::with_prelude() else { return };
    elab.set_kernel_workers(total_budget.max(1));
    elab.set_gate(Arc::clone(gate));
    let mut session = SemanticSession::new(Some(cache_dir.to_path_buf()))
        .with_freshness(freshness)
        .without_process_world();
    let mod_refs: Vec<&loader::Module> = modules.iter().map(|(m, _, _)| m).collect();
    session.expect_modules(&mod_refs);

    let n = modules.len();
    let at: std::collections::HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, (m, _, _))| (m.name.as_str(), i))
        .collect();
    let common_at = at.get(heather_elab::COMMON_MODULE).copied();
    let mut remaining_deps = vec![0usize; n];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut imports_of: Vec<Vec<String>> = Vec::with_capacity(n);
    for (i, (m, _, _)) in modules.iter().enumerate() {
        let mut imps = heather_cli::semantic::module_imports(&m.name, &m.src, common_at.is_some_and(|c| c < i));
        for t in heather_cli::semantic::tactic_imports_of(&m.name, &m.src) {
            if !imps.contains(&t) {
                imps.push(t);
            }
        }
        imps.retain(|d| at.get(d.as_str()).is_some_and(|&j| j < i));
        imps.sort();
        imps.dedup();
        for d in &imps {
            if let Some(&j) = at.get(d.as_str()) {
                remaining_deps[i] += 1;
                dependents[j].push(i);
            }
        }
        imports_of.push(imps);
    }
    let mut ready: Vec<usize> = (0..n).filter(|&i| remaining_deps[i] == 0).collect();
    type WarmResult = Result<heather_cli::semantic::CompletedModule, Box<dyn std::any::Any + Send>>;
    let (tx, rx) = std::sync::mpsc::channel::<WarmResult>();
    let mut in_flight = 0usize;
    let mut aborted = false;

    std::thread::scope(|scope| {
        let spawn_one = |prep: heather_cli::semantic::PreparedModule, tx: std::sync::mpsc::Sender<WarmResult>| {
            std::thread::Builder::new()
                .name("native-warm-worker".into())
                .stack_size(heather_elab::DECODE_THREAD_STACK)
                .spawn_scoped(scope, move || {
                    heather_elab::mark_thread_has_decode_stack();
                    let done = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                        let done = prep.execute(false);
                        heather_elab::clear_thread_caches();
                        done
                    }));
                    let _ = tx.send(done);
                })
                .is_ok()
        };

        while !ready.is_empty() || in_flight > 0 {
            while !aborted && in_flight < max_workers && !ready.is_empty() {
                let i = ready.remove(0);
                let (m, profile, _) = &modules[i];
                let wave = (in_flight + ready.len() + 1).min(max_workers);
                let worker_kw = (total_budget / wave).max(1);
                let worker_tw = (elab.theorem_workers().max(1) / wave).max(1);
                match session.prepare_parallel(&mut elab, i, m, *profile, Some(&imports_of[i]), worker_kw) {
                    heather_cli::semantic::ParallelPlan::Done(outcome) => {
                        if !outcome.errors.is_empty() {
                            aborted = true;
                            break;
                        }
                        for &d in &dependents[i] {
                            remaining_deps[d] -= 1;
                            if remaining_deps[d] == 0 {
                                ready.push(d);
                            }
                        }
                    }
                    heather_cli::semantic::ParallelPlan::Serial => {
                        let outcome = session.check_with_imports(&mut elab, m, *profile, Some(&imports_of[i]));
                        if !outcome.errors.is_empty() {
                            aborted = true;
                            break;
                        }
                        for &d in &dependents[i] {
                            remaining_deps[d] -= 1;
                            if remaining_deps[d] == 0 {
                                ready.push(d);
                            }
                        }
                    }
                    heather_cli::semantic::ParallelPlan::Spawn(prep) => {
                        if spawn_one(prep.with_theorem_workers(worker_tw), tx.clone()) {
                            in_flight += 1;
                        } else {
                            aborted = true;
                            break;
                        }
                    }
                }
            }
            if in_flight > 0 {
                let Ok(done) = rx.recv() else { break };
                let done = match done {
                    Ok(done) => done,
                    Err(panic) => std::panic::resume_unwind(panic),
                };
                in_flight -= 1;
                let idx = done.index;
                let outcome = session.commit_parallel(done);
                session.trim_states(4, true);
                if !outcome.errors.is_empty() {
                    aborted = true;
                    continue;
                }
                for &d in &dependents[idx] {
                    remaining_deps[d] -= 1;
                    if remaining_deps[d] == 0 {
                        ready.push(d);
                    }
                }
            } else if aborted {
                break;
            }
        }
    });
}

/// Sentinel returned internally by `vouched_only` fast-lane probes when a
/// request misses the zero-`Elaborator` vouched replay path and must be queued
/// onto the heavy daemon worker pool. Guarantees no output files were written.
pub(crate) const FAST_LANE_MISS: &str = "\x00__heather_fast_lane_miss__";

pub fn run(args: &[String]) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut stdout = std::io::stdout();
    let mut stderr = std::io::stderr();
    report_to(compile_in(&cwd, args, false, None, false, &mut stdout, &mut stderr), &mut stderr)
}

fn daemon_result_to_response(
    result: Result<(), String>,
    out: Vec<u8>,
    mut err: Vec<u8>,
) -> Option<(u8, String, String)> {
    let code = match result {
        Ok(()) => 0,
        Err(error) if error == FAST_LANE_MISS => return None,
        Err(error) => {
            if error.starts_with("error: ") {
                let _ = writeln!(err, "{error}");
            } else {
                let _ = writeln!(err, "error: {error}");
            }
            1
        }
    };
    Some((
        code,
        String::from_utf8_lossy(&out).into_owned(),
        String::from_utf8_lossy(&err).into_owned(),
    ))
}

pub(crate) fn run_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> (u8, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = compile_in(cwd, args, false, Some(daemon), false, &mut out, &mut err);
    daemon_result_to_response(res, out, err).expect("non-vouched-only compile_in never returns FAST_LANE_MISS")
}

pub(crate) fn try_vouched_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> Option<(u8, String, String)> {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = compile_in(cwd, args, false, Some(daemon), true, &mut out, &mut err);
    daemon_result_to_response(res, out, err)
}

pub(crate) fn reflect_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> (u8, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = compile_in(cwd, args, true, Some(daemon), false, &mut out, &mut err);
    daemon_result_to_response(res, out, err).expect("reflect_in_daemon never returns FAST_LANE_MISS")
}

pub(crate) fn write_elf_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> (u8, String, String) {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = elf::write_in(cwd, args, Some(daemon), false, &mut out, &mut err);
    daemon_result_to_response(res, out, err).expect("write_elf_in_daemon never returns FAST_LANE_MISS")
}

pub(crate) fn try_write_elf_vouched_in_daemon(
    cwd: &Path,
    args: &[String],
    daemon: &NativeDaemonCtx<'_>,
) -> Option<(u8, String, String)> {
    let mut out = Vec::new();
    let mut err = Vec::new();
    let res = elf::write_in(cwd, args, Some(daemon), true, &mut out, &mut err);
    daemon_result_to_response(res, out, err)
}

/// `reflect`: a word function's FunctionIR program and the theorem that it
/// evaluates to the function, as a module of their own, checked before it
/// is written; no code. A builder tool names the program to call the
/// function (`native_build`'s `call`, issues/native-build-reflected-helpers.md).
pub fn reflect(args: &[String]) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut stdout = std::io::stdout();
    let mut stderr = std::io::stderr();
    report_to(compile_in(&cwd, args, true, None, false, &mut stdout, &mut stderr), &mut stderr)
}

/// `warm-native`: check the modules `compile-x86` would check for the given
/// sources, the sources themselves included, through the same bundled prefix
/// and into the same stores, and nothing else: no certificate. The order is
/// every source's imports first (each module after its own), then the
/// sources. `--through M` stops after module `M`, so a caller can build a
/// long closure one module per process, each replaying the ones before it
/// under its own CPU rail; `--list` prints that order and `--unbuilt` the
/// modules in it that have no image in the store yet (read from the image
/// headers, `BuildPlan`), one per line, checking nothing.
///
/// Why it exists: a test's first `compile-x86` child over a cold store builds
/// its source and the whole closure under it before its certificate, under
/// one rail. Since the `runtime fn` examples import the generator's closure
/// and run the generator for every function, that is past the rail
/// (issues/master-red-2026-11-06.md), so `scripts/test` warms the store with
/// this first.
pub fn warm(args: &[String]) -> ExitCode {
    report(warm_closure(args))
}

fn warm_closure(args: &[String]) -> Result<(), String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut files = Vec::new();
    let mut cache = None;
    let mut through = None;
    let mut list = false;
    let mut unbuilt = false;
    let mut kernel_workers = None;
    let mut support_dir: Option<PathBuf> = None;
    let mut freshness = heather_cache::module_image::ImageFreshness::Exact;
    let mut extra_search: Vec<PathBuf> = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--accept-stale-images" => freshness = heather_cache::module_image::ImageFreshness::AcceptStale,
            "-L" => {
                let value = resolve_in(&cwd, Path::new(args.next().ok_or("-L needs a path")?));
                if !extra_search.contains(&value) { extra_search.push(value); }
            }
            "--support-dir" => {
                support_dir = Some(PathBuf::from(args.next().ok_or("--support-dir needs a path")?));
            }
            _ if arg.starts_with("--support-dir=") => {
                support_dir = Some(PathBuf::from(&arg["--support-dir=".len()..]));
            }
            "--cache-dir" => cache = Some(PathBuf::from(args.next().ok_or("--cache-dir needs a path")?)),
            "--through" => through = Some(args.next().ok_or("--through needs a module name")?.clone()),
            "--list" => list = true,
            "--unbuilt" => unbuilt = true,
            "--kernel-workers" => {
                let value = args.next().ok_or("--kernel-workers needs a count")?;
                kernel_workers = Some(value.parse::<usize>().ok().filter(|&n| n > 0)
                    .ok_or("--kernel-workers needs a positive integer")?);
            }
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`")),
            _ => files.push(PathBuf::from(arg)),
        }
    }
    if files.is_empty() || (!list && cache.is_none()) {
        return Err("usage: heather warm-native <file.hthr>... --cache-dir <dir> [--through <module> | --unbuilt] [--accept-stale-images] [--support-dir <dir>] [-L <dir>]... [--kernel-workers <n>]\n\
                    \x20      heather warm-native <file.hthr>... --list [--support-dir <dir>] [-L <dir>]...".into());
    }
    let support = support::load_support(&cwd, support_dir.as_deref(), true)?;
    let mut search = vec![support.root.join("std"), support.root.clone()];
    for dir in extra_search {
        if !search.contains(&dir) { search.push(dir); }
    }
    // Every file's imports in load order, each module at its first
    // appearance (which follows its own imports), the support modules left to
    // the prefix below; then the files themselves. Imports before every root,
    // so `--through` an import never checks a root.
    let bundled = support.names();
    let mut closure: Vec<loader::Module> = Vec::new();
    let mut roots: Vec<loader::Module> = Vec::new();
    let mut cyclic = None;
    for file in &files {
        let mut sources = match loader::load_providing(file, &search, &bundled) {
            Ok(modules) => modules,
            Err(e) if e.code() == "load/import-cycle" => {
                // As in compile-x86, resolve the support graph too. A
                // preloaded linear prefix cannot express a cycle through it.
                let support_paths: Vec<_> = support.modules.iter().map(|m| {
                    support.root.join(m.path.strip_prefix("lib").unwrap_or(&m.path))
                }).collect();
                let paths: Vec<_> = support_paths.iter().chain(&files).map(PathBuf::as_path).collect();
                let graph = loader::load_cyclic_graph(&paths, &search).map_err(|e| e.msg)?;
                closure = graph.sccs.iter().flatten().map(|&i| &graph.graph.modules[i])
                    .filter(|m| !bundled.contains(&m.name.as_str())).cloned().collect();
                roots.clear();
                cyclic = Some(graph);
                break;
            }
            Err(e) => return Err(e.msg),
        };
        roots.extend(sources.pop());
        for module in sources {
            if bundled.contains(&module.name.as_str()) || closure.iter().any(|m| m.name == module.name) { continue; }
            closure.push(module);
        }
    }
    for root in roots {
        if !closure.iter().any(|m| m.name == root.name) { closure.push(root); }
    }
    if let Some(name) = &through {
        if !closure.iter().any(|m| &m.name == name) {
            return Err(format!("`{name}` is not in the closure of {}", files.iter().map(|f| f.display().to_string()).collect::<Vec<_>>().join(", ")));
        }
    }
    if list {
        for module in &closure { println!("{}", module.name); }
        return Ok(());
    }
    if let Some(mut graph) = cyclic {
        let dir = cache.unwrap();
        let stdlib = support.root.join("std").canonicalize().ok();
        let profiles: Vec<_> = graph.graph.modules.iter()
            .map(|m| m.lint_profile_with(stdlib.as_deref())).collect();
        if unbuilt {
            let clean = heather_cli::semantic::probe_cyclic_clean_closure(&dir, freshness, &graph, &profiles);
            for &i in graph.sccs.iter().flatten() {
                let name = &graph.graph.modules[i].name;
                if clean[i].is_none() && !bundled.contains(&name.as_str()) { println!("{name}"); }
            }
            return Ok(());
        }
        // A --through boundary must include the entire component.
        if let Some(name) = through {
            let end = graph.sccs.iter().position(|g| g.iter().any(|&i| graph.graph.modules[i].name == name))
                .expect("through module checked above");
            graph.sccs.truncate(end + 1);
        }
        let (store, _) = heather_cache::Cache::open(dir.clone());
        let store = Arc::new(store);
        load_cyclic_modules(None, Some(&dir), freshness, kernel_workers, store.clone(),
            &graph, stdlib.as_deref(), &mut std::io::stderr())?;
        let mut clean = heather_cli::semantic::probe_cyclic_clean_closure(&dir, freshness, &graph, &profiles);
        let records = heather_cache::decl_cache::DeclRecordCache::new(&dir);
        for group in &graph.sccs {
            if clean[group[0]].is_none() {
                heather_cli::semantic::save_cyclic_scc_clean_stamp(&records, &graph, &profiles, group, &mut clean);
            }
        }
        return store.save().map_err(|err| format!("cache: could not write verdicts: {err}"));
    }
    if unbuilt {
        // The support prefix as `compile-x86` checks it, then the rest: a
        // key chains through its imports' interface hashes.
        let mut modules: Vec<loader::Module> = support.modules.clone();
        modules.extend(closure.iter().cloned());
        let plan = heather_cli::semantic::BuildPlan::new(cache.unwrap(), freshness, modules);
        for (i, m) in plan.modules().iter().enumerate() {
            if plan.state(i) != heather_cli::semantic::BuildState::Built && !bundled.contains(&m.name.as_str()) {
                println!("{}", m.name);
            }
        }
        return Ok(());
    }
    let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?;
    elab.set_kernel_workers(
        kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
    );
    elab.set_theorem_workers(
        heather_elab::theorem_workers_from_env()
            .or(kernel_workers)
            .or_else(heather_elab::kernel_workers_from_env)
            .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
    );
    // Both halves of the cache, as `compile-x86` opens them, so what is
    // written here is what its replay finds and vouches for.
    let dir = cache.unwrap();
    let (store, rejected) = heather_cache::Cache::open(dir.clone());
    if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
        eprintln!("{msg}");
    }
    let store = Arc::new(store);
    elab.set_gate(Arc::clone(&store) as Arc<dyn heather_elab::gate::KernelGate>);
    let mut session = SemanticSession::new(Some(dir)).with_freshness(freshness);
    let mut all_mods: Vec<&loader::Module> = support.modules.iter().collect();
    for module in &closure {
        all_mods.push(module);
        if through.as_deref() == Some(module.name.as_str()) { break; }
    }
    session.expect_modules(&all_mods);
    for module in &support.modules {
        check_module(&mut elab, &mut session, module)?;
    }
    for module in &closure {
        check_file(&mut elab, &mut session, module)?;
        if through.as_deref() == Some(module.name.as_str()) { break; }
    }
    // The verdicts too: without them the next replay re-checks every
    // declaration in the kernel, which is most of what warming saves.
    store.save().map_err(|err| format!("cache: could not write verdicts: {err}"))
}

/// `linked-exports <dir> [--check]`: write `<dir>/exports.rs`, the Rust
/// declarations of the exports `<dir>/EXPORTS.tsv` lists, from the table and
/// the signature each `<dir>/<function>.s` states
/// (`heather_cli::linked::exports_rs`), and `<dir>/constants.rs`, the
/// constants `<dir>/CONSTANTS.tsv` lists, from their `def`s
/// (`heather_cli::linked::constants_rs`), and `<dir>/kinds.rs`, the token
/// kinds of `lib/lang/lexer/lexer_kinds.hthr`'s table
/// (`heather_cli::linked::kinds_rs`). `--check` writes nothing and fails
/// where a file on disk is not that. `scripts/linked` runs it after the
/// assembly is rewritten.
///
/// `--rows` writes nothing and prints what `scripts/linked` compiles, the
/// table read as this does: a line for each row that has a file, its module,
/// its function as Heather names it, its symbol, and the entries compiled
/// with it as `compile-x86 --entry` names them, separated by spaces.
pub fn linked_exports(args: &[String]) -> ExitCode {
    report((|| {
        let (dir, check) = match args {
            [dir] => (Path::new(dir), false),
            [dir, flag] if flag == "--check" => (Path::new(dir), true),
            [dir, flag] if flag == "--rows" => {
                let path = Path::new(dir).join("EXPORTS.tsv");
                let rows = heather_cli::linked::exports(&std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?)?;
                for row in rows.iter().filter(|row| row.within.is_none()) {
                    let entries: Vec<String> = rows.iter().filter(|entry| entry.within.as_deref() == Some(row.symbol.as_str())).map(|entry| entry.entry()).collect();
                    println!("{}\t{}\t{}\t{}", row.module, row.function, row.symbol, entries.join(" "));
                }
                return Ok(());
            }
            // The `owned fn` rows: the module, the function, the symbol, and
            // the modules `compile-owned` loads besides the module's own
            // closure (what `scripts/linked`'s memo keys on).
            [dir, flag] if flag == "--owned-rows" => {
                let read = |name: &str| std::fs::read_to_string(Path::new(dir).join(name)).map_err(|e| format!("{}: {e}", Path::new(dir).join(name).display()));
                let imports: Vec<&str> = heather_cli::linked::OWNED_IMPORTS.iter().chain(heather_cli::linked::OWNED_CERT_IMPORTS)
                    .chain(heather_cli::linked::OWNED_SYSV_IMPORTS).chain(heather_cli::linked::OWNED_REFUSAL_IMPORTS).copied().collect();
                for row in heather_cli::linked::owned_exports(&read("OWNED.tsv")?, &read("EXPORTS.tsv")?)? {
                    println!("{}\t{}\t{}\t{}", row.module, row.function, row.symbol, imports.join(" "));
                }
                return Ok(());
            }
            _ => return Err("usage: heather linked-exports <generated dir> [--check | --rows | --owned-rows]".to_string()),
        };
        let read = |name: &str| std::fs::read_to_string(dir.join(name)).map_err(|e| format!("{}: {e}", dir.join(name).display()));
        let exports = heather_cli::linked::exports_rs(&read("EXPORTS.tsv")?, &|function| read(&format!("{function}.s")))?;
        let owned = heather_cli::linked::owned_rs(&read("OWNED.tsv")?, &read("EXPORTS.tsv")?, &|symbol| read(&format!("{symbol}.s")))?;
        // A row's module is named from the repository's root, where
        // `scripts/linked` runs this.
        let module = |path: &str| std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"));
        let constants = heather_cli::linked::constants_rs(&read("CONSTANTS.tsv")?, &module)?;
        let kinds = heather_cli::linked::kinds_rs(&module)?;
        let mut stale = Vec::new();
        for (name, text) in [("exports.rs", exports), ("owned.rs", owned), ("constants.rs", constants), ("kinds.rs", kinds)] {
            let path = dir.join(name);
            if std::fs::read_to_string(&path).is_ok_and(|on_disk| on_disk == text) {
                println!("{name}: unchanged");
            } else if check {
                stale.push(format!("{} is stale: run scripts/linked", path.display()));
            } else {
                std::fs::write(&path, text).map_err(|e| format!("{}: {e}", path.display()))?;
                println!("{name}: rewritten");
            }
        }
        if stale.is_empty() { Ok(()) } else { Err(stale.join("\n")) }
    })())
}

/// `write-elf` (`native/elf.rs`).
pub fn write_elf(args: &[String]) -> ExitCode {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let mut stdout = std::io::stdout();
    let mut stderr = std::io::stderr();
    report_to(elf::write_in(&cwd, args, None, false, &mut stdout, &mut stderr), &mut stderr)
}

fn report(result: Result<(), String>) -> ExitCode {
    let mut stderr = std::io::stderr();
    report_to(result, &mut stderr)
}

fn report_to(result: Result<(), String>, err: &mut dyn std::io::Write) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        // A diagnostic with its file's snippet (`check_file`) is headed already.
        Err(error) if error.starts_with("error: ") => {
            let _ = writeln!(err, "{error}");
            ExitCode::from(1)
        }
        Err(error) => {
            let _ = writeln!(err, "error: {error}");
            ExitCode::from(1)
        }
    }
}

/// A closed bitvector in a generated certificate: its bits written out,
/// least significant first, which the elaborator packs into one kernel
/// vector literal (`Term::VecLit`, docs/kernel/bitvector-literal-entry-design.md
/// §3) — a word the kernel reads in one step, where `BitVec::ofNat(width, n)`
/// is a fold it runs a bit at a time.
fn word_literal(width: u32, n: u64) -> String {
    let bits: Vec<&str> = (0..width).map(|i| if i < 64 && n >> i & 1 == 1 { "True" } else { "False" }).collect();
    format!("@bitvec::BitVec::from_bits({width}, [{}])", bits.join(", "))
}

fn symbol_ok(name: &str) -> bool {
    let mut chars = name.chars();
    chars.next().is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

fn compile_in(
    cwd: &Path,
    args: &[String],
    program_only: bool,
    daemon: Option<&NativeDaemonCtx<'_>>,
    vouched_only: bool,
    out: &mut dyn std::io::Write,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    let mut positional = Vec::new();
    let mut output = None;
    let mut cache = None;
    let mut timings = None;
    let mut kernel_workers = None;
    // The label, where it is not the one the function's name derives.
    let mut symbol = None;
    // Other functions of the program to export beside the function: each a
    // module and a function in it.
    let mut entries: Vec<(String, String)> = Vec::new();
    // Whether to print what the optimizer's replays did, in the rules'
    // words (`--explain-optimizer`), and the rules not applied where their
    // nodes fit (`--explain-optimizer=all`).
    let mut explain = verified::Explain::No;
    // `--stack <bytes>`: the stack a function that calls itself, or calls
    // one that does, may ask for below its return address. The compile
    // gives its recursions as many levels as fit
    // (docs/native/runtime-fn-recursion-design.md).
    let mut stack: Option<u64> = None;
    // `--accept-stale-images`: replay images another build of the compiler
    // wrote, as `heather check` and `write-elf` do under the flag (the
    // stale test lanes pass it, so the native tests replay what the library
    // gate replayed into the same store).
    let mut freshness = heather_cache::module_image::ImageFreshness::Exact;
    let mut support_dir: Option<PathBuf> = None;
    let mut extra_search: Vec<PathBuf> = Vec::new();
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--accept-stale-images" => freshness = heather_cache::module_image::ImageFreshness::AcceptStale,
            "--no-daemon" | "--daemon" => {}
            "--socket" => { let _ = args.next(); }
            _ if arg.starts_with("--socket=") => {}
            "--support-dir" => {
                support_dir = Some(PathBuf::from(args.next().ok_or("--support-dir needs a path")?));
            }
            _ if arg.starts_with("--support-dir=") => {
                support_dir = Some(PathBuf::from(&arg["--support-dir=".len()..]));
            }
            "--entry" => {
                let value = args.next().ok_or("--entry needs a function, as `<module>::<function>`")?;
                match value.split_once("::") {
                    Some((module, function)) if symbol_ok(module) && symbol_ok(function) => entries.push((module.to_string(), function.to_string())),
                    _ => return Err(format!("--entry `{value}` is not `<module>::<function>`, the function an ASCII C/assembly identifier")),
                }
            }
            "--symbol" => {
                let value = args.next().ok_or("--symbol needs a name")?;
                if !symbol_ok(value) { return Err(format!("--symbol `{value}` is not an ASCII C/assembly identifier")); }
                symbol = Some(value.clone());
            }
            "-o" | "-L" | "--cache-dir" | "--item-timings" | "--timings" => {
                let value = resolve_in(cwd, Path::new(args.next().ok_or_else(|| format!("{arg} needs a path"))?));
                match arg.as_str() {
                    "-o" => output = Some(value),
                    "-L" => { if !extra_search.contains(&value) { extra_search.push(value); } }
                    "--item-timings" | "--timings" => timings = Some(value),
                    _ => cache = Some(value),
                }
            }
            "--kernel-workers" => {
                let value = args.next().ok_or("--kernel-workers needs a count")?;
                let n: usize = value
                    .parse()
                    .map_err(|_| "--kernel-workers needs a positive integer".to_string())?;
                if n == 0 {
                    return Err("--kernel-workers needs a positive integer".into());
                }
                kernel_workers = Some(n);
            }
            "--stack" => {
                let value = args.next().ok_or("--stack needs a count of bytes")?;
                stack = Some(value.parse().map_err(|_| format!("--stack `{value}` is not a count of bytes"))?);
            }
            "--explain-optimizer" => explain = verified::Explain::Used,
            "--explain-optimizer=all" => explain = verified::Explain::All,
            _ if arg.starts_with('-') => return Err(format!("unknown option `{arg}`")),
            _ => positional.push(arg.as_str()),
        }
    }
    if positional.len() != 2 || output.is_none() {
        return Err(if program_only {
            "usage: heather reflect <file.hthr> <function> -o <output.hthr> [--support-dir <dir>] [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--kernel-workers <n>]"
        } else {
            "usage: heather compile-x86 <file.hthr> <function> -o <output.s> [--symbol <name>] [--entry <module>::<function>]... [--stack <bytes>] [--explain-optimizer[=all]] [--support-dir <dir>] [-L <dir>]... [--cache-dir <dir>] [--accept-stale-images] [--timings <file.tsv>] [--kernel-workers <n>]"
        }.into());
    }
    if program_only && (!entries.is_empty() || symbol.is_some()) {
        return Err("--entry and --symbol are compile-x86's: a reflected program is named whole".into());
    }
    if program_only && explain != verified::Explain::No { return Err("--explain-optimizer is compile-x86's: a reflected program is not optimized".into()); }
    let source = resolve_in(cwd, Path::new(positional[0]));
    // The function as its module names it: a name, or a method's path
    // (`List::raise_letters`). Its symbol is the label, and names the
    // certificate's declarations: the one `--symbol` gives, or the one the
    // path derives (`list_raise_letters`, `heather_cli::linked::symbol_of`).
    let function = positional[1];
    let derived = heather_cli::linked::symbol_of(function)
        .ok_or("function must be a name or a method's path (`Type::method`), each segment an ASCII C/assembly identifier")?;
    if program_only && function.contains("::") {
        return Err("reflect takes a function by its name: a method is compiled by compile-x86".into());
    }
    let symbol = symbol.unwrap_or(derived);
    let symbol = symbol.as_str();
    let output = output.unwrap();
    if program_only {
        if output.extension().and_then(|s| s.to_str()) != Some("hthr") || output.file_stem().and_then(|s| s.to_str()).is_none_or(|stem| !symbol_ok(stem)) {
            return Err("the program's module must be a .hthr file named by an identifier".into());
        }
    } else if output.extension().and_then(|s| s.to_str()) != Some("s") {
        return Err("assembly output must have the .s extension".into());
    }
    let certificate = output.with_extension("certificate.hthr");
    // What is checked is written first, under a name that is not the
    // published one: a refusal or a build killed mid-check points into a file
    // that exists. Replaced on every build, and removed once the certificate
    // is published.
    let unchecked = certificate.with_extension("unchecked.hthr");
    // Refuse replacement, including symlinks: failed builds cannot leave a
    // previous body looking like the newly checked result.
    for path in [&output, &certificate] {
        if path.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", path.display()));
        }
    }
    // Locate and load the coherent native support library once before reading
    // the user closure. In daemon mode the client has already forwarded its
    // own `HEATHER_LIB_DIR` as `--support-dir`, so the daemon does not read
    // its startup environment.
    let scan_time = crate::daemon::phase("sources");
    let support = support::load_support(cwd, support_dir.as_deref(), daemon.is_none())?;
    let mut search = vec![support.root.join("std"), support.root.clone()];
    for dir in extra_search {
        if !search.contains(&dir) { search.push(dir); }
    }
    // A program may import the native support library by its module names,
    // which are provided directly from the selected support corpus.
    let bundled = support.names();
    let loaded_acyclic = match daemon {
        Some(d) => {
            let mut scan = d.scan_cache.lock().unwrap();
            loader::load_providing_cached(&source, &search, &bundled, Some(&mut scan))
        }
        None => loader::load_providing_cached(&source, &search, &bundled, None),
    };
    let (sources, source_hashes, cyclic_graph) = match loaded_acyclic {
        Ok((s, h)) => (s, h, None),
        Err(e) if e.code() == "load/import-cycle" => {
            let (cg, h) = loader::load_extra_then_cyclic(&source, &search, &bundled)
                .map_err(|e2| e2.msg)?;
            let s = cg.graph.modules.clone();
            (s, h, Some(cg))
        }
        Err(e) => return Err(e.msg),
    };
    let canonical = source.canonicalize().map_err(|e| format!("{}: {e}", source.display()))?;
    let root_name = sources
        .iter()
        .find(|m| m.path == canonical)
        .or_else(|| sources.last())
        .ok_or("empty source closure")?
        .name
        .clone();

    drop(scan_time);
    let replay_time = crate::daemon::phase("lookup");
    // Open or fork the verdict store before loading modules so resident
    // requests reuse the daemon's parsed store and shared Merkle worlds.
    let (cache_scope, verdicts): (Option<PathBuf>, Option<Arc<heather_cache::Cache>>) = match (&cache, daemon) {
        (Some(dir), Some(d)) => {
            let (scope, store) = (d.open_cache)(dir, err);
            (Some(scope), Some(store))
        }
        (Some(dir), None) => {
            let (store, rejected) = heather_cache::Cache::open(dir.clone());
            if let Some(msg) = rejected.as_ref().and_then(|r| r.message()) {
                let _ = writeln!(err, "{msg}");
            }
            (None, Some(Arc::new(store)))
        }
        (None, _) => (None, None),
    };
    let gate: Arc<dyn heather_elab::gate::KernelGate> = match (&verdicts, daemon) {
        (Some(store), _) => Arc::clone(store) as Arc<dyn heather_elab::gate::KernelGate>,
        (None, Some(d)) => Arc::new(d.in_process_cache.fork()),
        (None, None) => Arc::new(heather_cache::Cache::in_process()),
    };

    // Validate any source modules that shadow support library names up front,
    // and build the ordered `(module, lint_profile, is_support)` list + keys.
    let mut keys: Vec<(String, [u8; 32])> =
        Vec::with_capacity(support.modules.len() + sources.len());
    for (m, &h) in support.modules.iter().zip(support.hashes.iter()) {
        keys.push((m.name.clone(), h));
    }
    let base_len = keys.len();
    for (module, &h) in sources.iter().zip(source_hashes.iter()) {
        if let Some(support_mod) = support.find(&module.name) {
            if module.src != support_mod.src {
                return Err(format!(
                    "source module `{}` differs from the selected native support library ({})",
                    module.name,
                    support.root.display(),
                ));
            }
        } else {
            keys.push((module.name.clone(), h));
        }
    }

    let prefix = format!("{symbol}_native");
    let certificate_module = format!("{prefix}_certificate");
    let explain_tag: u8 = match explain {
        verified::Explain::No => 0,
        verified::Explain::Used => 1,
        verified::Explain::All => 2,
    };
    let memo_path = (!program_only && timings.is_none())
        .then(|| {
            cache.as_deref().map(|dir| {
                answers::CompileX86Memo::path(
                    dir,
                    &keys,
                    &root_name,
                    function,
                    symbol,
                    stack,
                    &entries,
                    explain_tag,
                )
            })
        })
        .flatten();

    // Zero-Elaborator vouched replay fast path: when an untrusted
    // `CompileX86Memo` exists under `<cache>/native-answers/x86-*.bin`,
    // reconstruct its assembly text and verify a cryptographic voucher in the
    // verdict store binding `(SemanticsIdentity, freshness policy, transitive
    // source hashes, certificate_module, certificate_text, assembly_text,
    // explain_out)`. Any tampering, source edit, or semantics change misses
    // the voucher and falls through to full elaboration, lowering, and kernel
    // checking. An `Exact` run never accepts an `AcceptStale` voucher.
    if let Some(path) = &memo_path
        && let Some(memo) = answers::CompileX86Memo::load(path)
        && memo.certificate_module == certificate_module
        && !memo.exported.is_empty()
    {
        let assembly_text = program_assembly(&memo.exported, &memo.bytes, &memo.certificate_text);
        let memo_vouchers = x86_memo_voucher_keys(
            freshness,
            &keys,
            &certificate_module,
            &memo.certificate_text,
            &assembly_text,
            &memo.explain_out,
        );
        if admits_voucher(gate.as_ref(), memo_vouchers) {
            if !memo.explain_out.is_empty() {
                let _ = out.write_all(&memo.explain_out);
            }
            if unchecked.symlink_metadata().is_ok() {
                std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
            }
            let _ = writeln!(err, "certificate `{certificate_module}` vouched from store");
            write_new(&certificate, memo.certificate_text.as_bytes())?;
            write_new(&output, assembly_text.as_bytes())?;
            let _ = writeln!(
                out,
                "{}: {} certified program bytes, `{symbol}` at offset {}, its RET included",
                output.display(),
                memo.bytes.len(),
                memo.exported[0].2,
            );
            for (entry, _, at) in &memo.exported[1..] {
                let _ = writeln!(out, "  `{entry}`, a function of the same program, at offset {at}");
            }
            let _ = writeln!(out, "certificate: {}", certificate.display());
            return Ok(());
        }
        crate::daemon::miss("no-voucher");
    }
    if !program_only {
        crate::daemon::miss(if memo_path.is_none() { "memo-disabled" } else { "no-memo" });
    }
    if vouched_only {
        return Err(FAST_LANE_MISS.into());
    }
    drop(replay_time);
    let imports_time = crate::daemon::phase("imports");

    let stdlib_dir = support
        .root
        .join("std")
        .canonicalize()
        .ok()
        .or_else(|| cwd.join(loader::STDLIB_DIR).canonicalize().ok());
    let mut to_load: Vec<(loader::Module, LintProfile, bool)> = Vec::with_capacity(keys.len());
    for m in &support.modules {
        to_load.push((m.clone(), support_profile(m), true));
    }
    for module in &sources {
        if support.find(&module.name).is_none() {
            let profile = module.lint_profile_with(stdlib_dir.as_deref());
            to_load.push((module.clone(), profile, false));
        }
    }

    // What the reads answered on an earlier compile over this store, kept
    // beside its images (`answers.rs`): keyed by this build, the sources
    // below and the text of every module a read stands on.
    let answers = answers::Answers::new(
        cache.as_deref(),
        support.modules.iter().map(|m| (m.name.as_str(), m.src.as_str()))
            .chain(sources.iter().map(|module| (module.name.as_str(), module.src.as_str()))),
    );

    let (mut elab, mut session, run_scope) = if let Some(path) = &timings {
        // Local `--timings` path: enable instrumentation before loading modules
        // so module replay phases (`image_decode_ns`, `image_recheck_ns`) are attributed.
        let mut elab = Elaborator::with_prelude().map_err(|e| format!("prelude: {e}"))?;
        elab.set_kernel_workers(
            kernel_workers.or_else(heather_elab::kernel_workers_from_env).unwrap_or(heather_elab::DEFAULT_KERNEL_WORKERS),
        );
        elab.set_theorem_workers(
            heather_elab::theorem_workers_from_env()
                .or(kernel_workers)
                .or_else(heather_elab::kernel_workers_from_env)
                .unwrap_or(heather_elab::DEFAULT_THEOREM_WORKERS),
        );
        elab.enable_item_timings();
        heather_elab::stats::live_table(path).map_err(|e| format!("{}: {e}", path.display()))?;
        if elab.kernel_workers() == 1 {
            elab.enable_value_metrics();
        } else {
            let _ = writeln!(
                err,
                "--kernel-workers {}: value-machine columns off (the collector is per-elaborator)",
                elab.kernel_workers(),
            );
        }
        let run_scope = Some(heather_elab::stats::scope(heather_elab::stats::ScopeKind::Run, "", ""));
        elab.set_gate(Arc::clone(&gate));
        let mut session = SemanticSession::new(cache.clone()).with_freshness(freshness);
        if let Some(cg) = &cyclic_graph {
            elab = check_cyclic_modules(elab, None, cache.as_deref(), freshness, cg, stdlib_dir.as_deref(), err)?;
        } else {
            let mod_refs: Vec<&loader::Module> = to_load.iter().map(|(m, _, _)| m).collect();
            session.expect_modules(&mod_refs);
            for (module, profile, is_bundled) in &to_load {
                if *is_bundled {
                    check_module_to(&mut elab, &mut session, module, *profile, err)?;
                } else {
                    check_file_to(&mut elab, &mut session, module, *profile, err)?;
                }
            }
        }
        (elab, session, run_scope)
    } else if let Some(cg) = &cyclic_graph {
        let elab = load_cyclic_modules(
            daemon,
            cache.as_deref(),
            freshness,
            kernel_workers,
            Arc::clone(&gate),
            cg,
            stdlib_dir.as_deref(),
            err,
        )?;
        let session = SemanticSession::new(cache.clone()).with_freshness(freshness);
        (elab, session, None)
    } else {
        let (elab, session) = load_prefix_and_modules(
            daemon,
            cache.as_deref(),
            &cache_scope,
            freshness,
            kernel_workers,
            Arc::clone(&gate),
            &to_load,
            &keys,
            base_len,
            err,
        )?;
        (elab, session, None)
    };
    drop(imports_time);
    let source_name = format!("{root_name}::{function}");
    if program_only {
        let program = verified::reflect(&elab, &source_name)?;
        // The program and its agreement, a module checked as any other
        // before it is written. Untrusted, as every generated text is: the
        // kernel checks that the program evaluates to the function.
        let module = output.file_stem().and_then(|s| s.to_str()).unwrap_or_default().to_string();
        let mut text = format!("// Generated by `heather reflect {} {symbol}`: `{root_name}::{symbol}` reflected into a\n\
            // FunctionIR program, `{prefix}_program()`, its function {} the source function\n\
            // (`{prefix}_agrees`). Regenerate rather than edit.\n", positional[0], program.root);
        for name in verified::PROGRAM_IMPORTS { text.push_str(&format!("import {name};\n")); }
        text.push_str(&verified::owner_imports(&program));
        text.push_str(&verified::program_text(&prefix, &program));
        text.push_str(&verified::agreement_text(&prefix, &program));
        // Laid out as `heather fmt` lays out the library it is checked into.
        let text = heather_syntax::fmt::format_source(&text);
        let unchecked = output.with_extension("unchecked.hthr");
        if unchecked.symlink_metadata().is_ok() {
            std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        }
        write_new(&unchecked, text.as_bytes())?;
        let checked = check_file_to(
            &mut elab,
            &mut session,
            &loader::Module { name: module, path: unchecked.clone(), src: text.clone() },
            LintProfile::Default,
            err,
        );
        drop(run_scope);
        if let (Some(store), Some(dir)) = (&verdicts, &cache) {
            match (daemon, &cache_scope) {
                (Some(d), Some(scope)) => (d.save_cache)(dir, scope, store, err),
                _ => if let Err(e) = store.save() {
                    let _ = writeln!(err, "cache: could not write verdicts: {e}");
                },
            }
        }
        checked?;
        write_new(&output, text.as_bytes())?;
        std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        let _ = writeln!(out, "{}: `{symbol}` as a FunctionIR program of {} functions, its agreement checked", output.display(), program.functions.len());
        return Ok(());
    }
    // A function runs only when it is marked: `runtime fn f` publishes its
    // program and the program's agreement (from its `Compile` instance and
    // its callees', docs/native/runtime-fn-setups-design.md §16.9), loops
    // included (§16.11). The Rust reflector stays only for what the default
    // setup does not compile yet, tests through `Bool` helpers; anything
    // else unmarked is refused, naming the marker.
    let lower_time = crate::daemon::phase("lowering");
    let published = |member: &str| elab.qualified_global(&format!("{source_name}::{member}")).is_some();
    let mut shape = if published("runs_over") {
        // A function that stores into its span publishes its run at every
        // file: the word it answers and the span as it leaves it
        // (docs/native/native-library-exports-design.md §7).
        verified::runtime_shape(&elab, &prefix, &root_name, &source_name, verified::Spans::Written, 0)?
    } else if published("compile") {
        // One that reads spans publishes its agreement at every file.
        let spans = if published("agrees_over") { verified::Spans::Read } else { verified::Spans::None };
        let shape = verified::runtime_shape(&elab, &prefix, &root_name, &source_name, spans, 0)?;
        match shape.leveled {
            false => shape,
            // A program with a function that calls itself: its recursions
            // are given as many levels as the stack it may ask for holds,
            // found from its rows at one level and at two.
            true => {
                let budget = stack.unwrap_or(verified::DEFAULT_STACK);
                let more = verified::levels_within(&elab, &answers, &prefix, &format!("{prefix}_certificate"), &shape, budget)
                    .map_err(|why| format!("verified lowering: {why}"))?;
                verified::runtime_shape(&elab, &prefix, &root_name, &source_name, spans, more)?
            }
        }
    } else {
        let program = verified::reflect(&elab, &source_name)?;
        if !program.functions.iter().any(|function| function.helped) {
            return Err(format!("`{function}` is not a runtime fn: mark it `runtime fn {function}`, and the functions it calls, with `import runtime;` \
                (docs/native/runtime-fn-setups-design.md §16.9)"));
        }
        verified::Shape::reflected(&prefix, &program)
    };
    // The program's other functions to export: one program, emitted once,
    // with a label and a `_returns` for each
    // (docs/native/native-library-exports-design.md §6.3).
    if !entries.is_empty() {
        if shape.marks.is_none() && !published("names") {
            return Err(format!("`{function}` publishes no program of named functions: an entry is another function of a `runtime fn`'s program"));
        }
        for (module, entry) in &entries {
            if entry == symbol { return Err(format!("--entry `{module}::{entry}` is the function compiled")); }
            // The file's own label for the start of the program.
            if *entry == format!("{symbol}_program") { return Err(format!("--entry `{module}::{entry}` has the name of the program's label")); }
            if elab.qualified_global(&format!("{module}::{entry}")).is_none() {
                return Err(format!("--entry `{module}::{entry}` is no function `{function}`'s module reaches"));
            }
        }
        verified::runtime_entries(&elab, &prefix, &root_name, &source_name, &mut shape, &entries)?;
    }
    // What the code takes, as the certificate's `_returns` states it: a span
    // is an address and a length, the spans first; and the stack its premise
    // asks for below the return address.
    // A span the program stores into is one its caller lends to write.
    // A record returned through memory takes the structure's address
    // first, which the signature states by its count of words (§16.20).
    let spans = if shape.sret.is_some() { 0 } else { shape.lent.as_ref().map_or(0, |counts| counts[shape.root] as usize) };
    let written = |span: usize| shape.marks.as_ref().is_some_and(|marks| marks.get(span) == Some(&true));
    let mut kinds: Vec<_> = (0..spans).map(|span| if written(span) { heather_cli::linked::Kind::SpanMut } else { heather_cli::linked::Kind::Span }).collect();
    kinds.resize(shape.arity - spans, heather_cli::linked::Kind::Word);
    // A program in the fragment that the lowering then refuses is a defect
    // of the lowering or its planner, never a reason to certify it another
    // way.
    let mut explain_buf = Vec::new();
    let compiled = verified::compile(&elab, &answers, &prefix, &certificate_module, &shape, explain, &mut explain_buf);
    if !explain_buf.is_empty() {
        let _ = out.write_all(&explain_buf);
    }
    let compiled = compiled.map_err(|why| format!("verified lowering: {why}"))?;
    let signature = heather_cli::linked::Signature { kinds, stack: compiled.room, results: match (&shape.sret, &shape.rest) {
        (Some((more, _)), _) => more + 1,
        (None, Some(_)) => 2,
        (None, None) => 1,
    } };
    let proof = compiled.text;
    drop(lower_time);
    // The root, then the program's other entries: each a function of words.
    let mut exported = vec![(symbol.to_string(), signature, compiled.entry)];
    for ((entry, at), room) in shape.entries.iter().zip(&compiled.entries).zip(&compiled.rooms) {
        let signature = heather_cli::linked::Signature { kinds: vec![heather_cli::linked::Kind::Word; entry.arity], stack: *room, results: 1 };
        exported.push((entry.symbol.clone(), signature, *at));
    }
    let assembly_text = program_assembly(&exported, &compiled.bytes, &proof);
    let can_vouch = timings.is_none();
    let vouchers = can_vouch.then(|| cert_voucher_keys(freshness, &keys, &certificate_module, &proof));
    let memo_vouchers = can_vouch.then(|| {
        x86_memo_voucher_keys(freshness, &keys, &certificate_module, &proof, &assembly_text, &explain_buf)
    });
    if let Some(vouchers) = vouchers
        && admits_voucher(gate.as_ref(), vouchers)
    {
        drop(run_scope);
        if let Some((mv, _)) = memo_vouchers
            && !gate.admits_replay(&mv)
        {
            gate.replay_accepted(&mv);
            if let (Some(store), Some(dir)) = (&verdicts, &cache) {
                match (daemon, &cache_scope) {
                    (Some(d), Some(scope)) => (d.save_cache)(dir, scope, store, err),
                    _ => if let Err(e) = store.save() {
                        let _ = writeln!(err, "cache: could not write verdicts: {e}");
                    },
                }
            }
        }
        if unchecked.symlink_metadata().is_ok() {
            std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        }
        let _ = writeln!(err, "certificate `{certificate_module}` vouched from store");
    } else {
        let _ = writeln!(err, "checking the lowering, source agreement, bytes and return certificate in {}", unchecked.display());
        // Check the generated leaf certificate directly against `elab` and its
        // kernel gate (verdict store) without rebuilding a separate `world_before`,
        // journaling a `ModuleDelta`, relocating back into `elab`, or publishing
        // a multi-MB `.hmi` module image that nothing imports. Warm repeat runs
        // are vouched in O(1) via `cert_voucher_keys` above.
        if unchecked.symlink_metadata().is_ok() {
            std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
        }
        write_new(&unchecked, proof.as_bytes())?;
        let certificate_time = crate::daemon::phase("certificate-check");
        let checked = check_certificate_direct(
            &mut elab,
            &loader::Module {
                name: certificate_module.clone(),
                path: unchecked.clone(),
                src: proof.clone(),
            },
            LintProfile::Default,
        );
        drop(run_scope);
        let verified = checked.and_then(|()| refuse_assumptions(&elab, &certificate_module, &unchecked));
        drop(certificate_time);
        if verified.is_ok() {
            if let Some((voucher, _)) = vouchers {
                gate.replay_accepted(&voucher);
            }
            if let Some((mv, _)) = memo_vouchers {
                gate.replay_accepted(&mv);
            }
        }
        // Written whether or not the certificate was accepted: every entry is a
        // declaration the kernel did accept.
        if let (Some(store), Some(dir)) = (&verdicts, &cache) {
            match (daemon, &cache_scope) {
                (Some(d), Some(scope)) => (d.save_cache)(dir, scope, store, err),
                _ => if let Err(e) = store.save() {
                    let _ = writeln!(err, "cache: could not write verdicts: {e}");
                },
            }
        }
        // A refused certificate is the case worth attributing, so the table is
        // written before the failure is reported.
        if let Some(path) = &timings {
            heather_elab::stats::dump(
                &heather_elab::stats::Dest::File(path.clone()),
                &elab.take_item_timings(),
            )
            .map_err(|e| format!("{}: {e}", path.display()))?;
            if let Some(report) = elab.value_conv_miss_report().filter(|r| !r.is_empty()) {
                let beside = path.with_extension("conv-miss.txt");
                std::fs::write(&beside, report).map_err(|e| format!("{}: {e}", beside.display()))?;
                let _ = writeln!(err, "conversion-miss report in {}", beside.display());
            }
        }
        verified?;
        std::fs::remove_file(&unchecked).map_err(|e| format!("{}: {e}", unchecked.display()))?;
    }
    // The answers the certificate stands on, now that it has checked: a
    // read that went into a refused one is never remembered.
    let (remembered, evaluated) = answers.counts();
    let _ = writeln!(err, "reads: {remembered} answered from the store, {evaluated} evaluated");
    if let Err(e) = answers.save() {
        let _ = writeln!(err, "cache: could not write the reads' answers: {e}");
    }
    if let Some(path) = &memo_path {
        let memo = answers::CompileX86Memo {
            certificate_module,
            certificate_text: proof.clone(),
            explain_out: explain_buf,
            bytes: compiled.bytes.clone(),
            exported: exported.clone(),
        };
        if let Err(e) = memo.save(path) {
            let _ = writeln!(err, "cache: could not write compile-x86 memo: {e}");
        }
    }
    write_new(&certificate, proof.as_bytes())?;
    write_new(&output, assembly_text.as_bytes())?;
    let _ = writeln!(out, "{}: {} certified program bytes, `{symbol}` at offset {}, its RET included", output.display(), compiled.bytes.len(), compiled.entry);
    for (entry, _, at) in &exported[1..] { let _ = writeln!(out, "  `{entry}`, a function of the same program, at offset {at}"); }
    let _ = writeln!(out, "certificate: {}", certificate.display());
    Ok(())
}

/// Cryptographic voucher key proving that under the current compiler semantics
/// (`SemanticsIdentity::current()`), checking the exact ordered transitive
/// closure `keys` (every loaded module's name and source SHA-256) followed by
/// `cert_module` with exact source `cert_text` passed the kernel with zero
/// errors and zero axiom dependencies (`refuse_assumptions`).
///
/// Separate domain tags keep `ImageFreshness::Exact` strictly isolated from
/// `ImageFreshness::AcceptStale`: an `Exact` run accepts and mints only the
/// exact domain, while an `AcceptStale` run accepts either an `Exact` or an
/// `AcceptStale` voucher and mints only the `AcceptStale` domain. Because every
/// dependency's exact source hash is included (not merely its interface hash),
/// changing any imported module's source invalidates both domains immediately.
fn cert_voucher_key_domain(
    domain: &[u8],
    keys: &[(String, [u8; 32])],
    cert_module: &str,
    cert_text: &str,
) -> [u8; 32] {
    let mut h = heather_cache::sha256::Sha256::new();
    h.update(domain);
    h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
    h.update(&(keys.len() as u64).to_le_bytes());
    for (name, src_hash) in keys {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(src_hash);
    }
    h.update(&(cert_module.len() as u64).to_le_bytes());
    h.update(cert_module.as_bytes());
    h.update(&(cert_text.len() as u64).to_le_bytes());
    h.update(cert_text.as_bytes());
    h.finish()
}

pub(crate) fn cert_voucher_keys(
    freshness: ImageFreshness,
    keys: &[(String, [u8; 32])],
    cert_module: &str,
    cert_text: &str,
) -> ([u8; 32], Option<[u8; 32]>) {
    let exact = cert_voucher_key_domain(b"heather/cert-verified-axiom-free/1\0", keys, cert_module, cert_text);
    match freshness {
        ImageFreshness::Exact => (exact, None),
        ImageFreshness::AcceptStale => {
            let stale = cert_voucher_key_domain(
                b"heather/cert-verified-axiom-free-stale/1\0",
                keys,
                cert_module,
                cert_text,
            );
            (stale, Some(exact))
        }
    }
}

pub(crate) fn admits_voucher(
    gate: &dyn heather_elab::gate::KernelGate,
    (primary, exact_fallback): ([u8; 32], Option<[u8; 32]>),
) -> bool {
    exact_fallback.is_some_and(|k| gate.admits_replay(&k)) || gate.admits_replay(&primary)
}

/// Cryptographic voucher key binding a `compile-x86` memo's entire emitted
/// output (`certificate_module`, `certificate_text`, `assembly_text`, and
/// `explain_out`) to the exact compiler semantics (`SemanticsIdentity::current()`)
/// and full ordered transitive source closure `keys`, with separate `Exact` and
/// `AcceptStale` domains so `Exact` never accepts a stale-image voucher.
fn x86_memo_voucher_key_domain(
    domain: &[u8],
    keys: &[(String, [u8; 32])],
    cert_module: &str,
    cert_text: &str,
    assembly_text: &str,
    explain_out: &[u8],
) -> [u8; 32] {
    let mut h = heather_cache::sha256::Sha256::new();
    h.update(domain);
    h.update(&heather_cache::module_image::SemanticsIdentity::current().bytes());
    h.update(&(keys.len() as u64).to_le_bytes());
    for (name, src_hash) in keys {
        h.update(&(name.len() as u64).to_le_bytes());
        h.update(name.as_bytes());
        h.update(src_hash);
    }
    h.update(&(cert_module.len() as u64).to_le_bytes());
    h.update(cert_module.as_bytes());
    h.update(&(cert_text.len() as u64).to_le_bytes());
    h.update(cert_text.as_bytes());
    h.update(&(assembly_text.len() as u64).to_le_bytes());
    h.update(assembly_text.as_bytes());
    h.update(&(explain_out.len() as u64).to_le_bytes());
    h.update(explain_out);
    h.finish()
}

pub(crate) fn x86_memo_voucher_keys(
    freshness: ImageFreshness,
    keys: &[(String, [u8; 32])],
    cert_module: &str,
    cert_text: &str,
    assembly_text: &str,
    explain_out: &[u8],
) -> ([u8; 32], Option<[u8; 32]>) {
    let exact = x86_memo_voucher_key_domain(
        b"heather/compile-x86-output-verified/1\0",
        keys,
        cert_module,
        cert_text,
        assembly_text,
        explain_out,
    );
    match freshness {
        ImageFreshness::Exact => (exact, None),
        ImageFreshness::AcceptStale => {
            let stale = x86_memo_voucher_key_domain(
                b"heather/compile-x86-output-verified-stale/1\0",
                keys,
                cert_module,
                cert_text,
                assembly_text,
                explain_out,
            );
            (stale, Some(exact))
        }
    }
}

/// A certificate proves what it says only as far as the axioms it reaches
/// hold: an index bound or a specification the source assumed is a premise
/// of every theorem about the function, and the bytes carry no check for
/// it. So a certificate that reaches one is refused, by name, before
/// anything is published (issues/compile-x86-certifies-over-axioms.md).
pub(crate) fn refuse_assumptions(elab: &Elaborator, certificate_module: &str, unchecked: &Path) -> Result<(), String> {
    let own = format!("{certificate_module}::");
    let assumed: std::collections::BTreeSet<String> = elab
        .axiom_violations()
        .into_iter()
        .filter(|report| report.target.starts_with(&own))
        .flat_map(|report| report.axioms.into_iter().map(|used| used.axiom))
        .collect();
    if assumed.is_empty() {
        return Ok(());
    }
    let names = assumed.iter().map(|name| format!("`{name}`")).collect::<Vec<_>>().join(", ");
    Err(format!(
        "the certificate rests on the axiom{} {names}: the compiled bytes are certified only for a program proved without assumptions (the unpublished certificate is {})",
        if assumed.len() == 1 { "" } else { "s" },
        unchecked.display(),
    ))
}

/// A support module's lints: the standard library's for a file under
/// `lib/std`, as [`loader::Module::lint_profile`] reads it from the working
/// directory, but from the canonical logical path, so a compiler run outside
/// the repo keys its library the same way.
fn support_profile(module: &loader::Module) -> LintProfile {
    if module.path.starts_with("lib/std") { LintProfile::Stdlib } else { LintProfile::Default }
}

fn check_module(elab: &mut Elaborator, session: &mut SemanticSession, module: &loader::Module) -> Result<(), String> {
    let mut stderr = std::io::stderr();
    check_module_to(elab, session, module, support_profile(module), &mut stderr)
}

fn check_module_to_warnings(
    elab: &mut Elaborator,
    session: &mut SemanticSession,
    module: &loader::Module,
    profile: LintProfile,
    err: &mut dyn std::io::Write,
) -> Result<Vec<heather_elab::Warning>, String> {
    let outcome = session.check(elab, module, profile);
    for notice in outcome.notices { let _ = writeln!(err, "{notice}"); }
    if outcome.errors.is_empty() { Ok(outcome.warnings) } else {
        Err(outcome.errors.iter().map(|e| e.render(&module.src)).collect::<Vec<_>>().join("\n"))
    }
}

fn check_module_to(
    elab: &mut Elaborator,
    session: &mut SemanticSession,
    module: &loader::Module,
    profile: LintProfile,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    check_module_to_warnings(elab, session, module, profile, err).map(|_| ())
}

/// [`check_module`] for a module that is a file on disk: its diagnostics
/// name the file, with the offending line quoted.
pub(crate) fn check_file(elab: &mut Elaborator, session: &mut SemanticSession, module: &loader::Module) -> Result<(), String> {
    let mut stderr = std::io::stderr();
    check_file_to(elab, session, module, module.lint_profile(), &mut stderr)
}

fn check_file_to_warnings(
    elab: &mut Elaborator,
    session: &mut SemanticSession,
    module: &loader::Module,
    profile: LintProfile,
    err: &mut dyn std::io::Write,
) -> Result<Vec<heather_elab::Warning>, String> {
    let outcome = session.check(elab, module, profile);
    for notice in outcome.notices { let _ = writeln!(err, "{notice}"); }
    if outcome.errors.is_empty() { Ok(outcome.warnings) } else {
        let file = module.path.display().to_string();
        Err(outcome.errors.iter().map(|e| e.render_snippet(&module.src, &file)).collect::<Vec<_>>().join("\n"))
    }
}

pub(crate) fn check_file_to(
    elab: &mut Elaborator,
    session: &mut SemanticSession,
    module: &loader::Module,
    profile: LintProfile,
    err: &mut dyn std::io::Write,
) -> Result<(), String> {
    check_file_to_warnings(elab, session, module, profile, err).map(|_| ())
}

/// Check a generated leaf certificate directly on `elab` (with its installed
/// kernel gate / verdict store). Skips `SemanticSession`'s `world_before`
/// rebuild, `ModuleDelta` journaling, relocation, and `.hmi` publication: no
/// module imports a generated certificate, and warm runs short-circuit through
/// `cert_voucher_keys`.
pub(crate) fn check_certificate_direct(
    elab: &mut Elaborator,
    module: &loader::Module,
    profile: LintProfile,
) -> Result<(), String> {
    let _scope = heather_elab::stats::scope(heather_elab::stats::ScopeKind::Module, &module.name, "");
    elab.set_lint_profile(profile);
    // Generated certificates are long sequences of small `fn` definitions and
    // single-step `refl`/lemma theorems; Stage 3 parallel theorem elaboration
    // (`theorem_workers > 1`) snapshots the full elaborator per wave and
    // multiplies peak RSS ~5-7x without helping serial `fn` chains. Keep
    // parallel kernel checking (`kernel_workers`) enabled while running
    // certificate elaboration inline (`theorem_workers = 1`).
    let prev_thm_workers = elab.theorem_workers();
    elab.set_theorem_workers(1);
    let result = elab.elab_module_source(&module.name, &module.src);
    elab.set_theorem_workers(prev_thm_workers);
    elab.take_omega_reports();
    elab.take_warnings();
    match result {
        Ok(()) => Ok(()),
        Err(error) => {
            let file = module.path.display().to_string();
            Err(error.render_snippet(&module.src, &file))
        }
    }
}

fn write_new(path: &Path, contents: &[u8]) -> Result<(), String> {
    use std::io::Write;
    let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(path)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    file.write_all(contents).map_err(|e| format!("{}: {e}", path.display()))
}

// A whole program from the verified lowering: every function's code, its
// own frames and RETs included, each exported symbol at its function's
// label: the program's root first in `exported`, then any other of its
// functions exported beside it. What each takes is stated first, for
// whoever declares it (`heather_cli::linked`).
fn program_assembly(exported: &[(String, heather_cli::linked::Signature, usize)], bytes: &[u8], certificate: &str) -> String {
    let root = &exported[0].0;
    let abi = match certificate.matches("_sysv_entry<M>(").count() {
        0 => "the platform ABI around it is outside the proof",
        1 if certificate.contains("SysvIndirect<M>") => "verified System V hidden-result entry",
        1 if certificate.contains("SysvPair<M>") => "verified System V two-word result",
        1 if certificate.contains("SysvSpans<M>") => "verified System V span entry",
        n if n == exported.len() && certificate.contains("SysvSpans<M>") => "verified System V span and word entries",
        n if n == exported.len() => "verified System V word entry",
        _ => "verified System V word entries for additional symbols only",
    };
    let mut out = format!("# Heather certified program (bytes_level_routines); {abi}.\n");
    for (symbol, signature, _) in exported { out.push_str(&heather_cli::linked::header(symbol, signature)); }
    out.push_str(".text\n");
    for (symbol, _, _) in exported { writeln!(out, ".globl {symbol}\n.type {symbol}, @function").unwrap(); }
    writeln!(out, "{root}_program:").unwrap();
    // The code up to the first label, then each label and the code from it
    // to the next. A program whose first function is exported has nothing
    // before that label, and each label is written once: an assembler
    // refuses a second definition.
    let mut labels: Vec<(usize, &str)> = exported.iter().map(|(symbol, _, entry)| (*entry, symbol.as_str())).collect();
    labels.sort();
    let mut from = 0;
    for (at, label) in labels.iter().map(|(at, label)| (*at, Some(*label))).chain([(bytes.len(), None)]) {
        for line in bytes[from..at].chunks(12) {
            writeln!(out, "    .byte {}", line.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(", ")).unwrap();
        }
        if let Some(label) = label { writeln!(out, "{label}:").unwrap(); }
        from = at;
    }
    for (symbol, _, _) in exported { writeln!(out, ".size {symbol}, .-{symbol}").unwrap(); }
    out.push_str(".section .note.GNU-stack,\"\",@progbits\n");
    out
}

// The bundled proof library, checked through the store the native tests
// share with the library gate (`target/cli-check-images`): checked as the
// loader checks the same files, it replays the gate's images. Every
// replayed declaration is still kernel-checked.
//
// The gate is a verdict store with no file behind it: every declaration
// still faces the kernel once in this process, and a module's image moved
// into another module's world (where two import chains meet, such as grind's
// and the x86 model's) is vouched for by the verdicts this process recorded,
// as `warm-native` and `compile-x86` are by theirs. Without it each such
// world rechecked the whole of the moved chain in the kernel
// (`issues/grind-closure-cost.md`).
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_resident_cycles_resume_only_the_matching_checked_prefix() {
        use heather_cache::module_image::ImageFreshness::{AcceptStale, Exact};
        if std::env::var_os("HEATHER_KERNEL_SELF_CHECKS").is_some() { return; }
        let dir = std::env::temp_dir().join(format!("heather-native-resident-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let dir = dir.canonicalize().unwrap();
        let write = |name: &str, src: &str| std::fs::write(dir.join(format!("{name}.hthr")), src).unwrap();
        write("left", "import right;\nfn one() → Nat { next(0) }\n");
        write("right", "import left;\nfn next(n: Nat) → Nat { Succ(n) }\n");
        write("client", "import left;\ntheorem ok(): one() = 1 { refl }\n");
        let ctx = NativeDaemonCtx {
            prelude_image: &Arc::new(Elaborator::with_prelude().unwrap().semantic_image()),
            scan_cache: &Mutex::default(),
            worlds: &Mutex::default(),
            base_lock: &Mutex::new(()),
            open_cache: &|_, _| unreachable!(),
            save_cache: &|_, _, _, _| unreachable!(),
            in_process_cache: &heather_cache::Cache::in_process(),
            shared_deltas: &Arc::new(SharedDeltaCache::new()),
        };
        let run = |policy| {
            let (_, _, _, graph) = load_with_support(Some(&ctx), &dir.join("client.hthr"),
                std::slice::from_ref(&dir), &["left"]).unwrap();
            load_cyclic_modules(Some(&ctx), Some(&dir), policy, Some(1),
                Arc::new(ctx.in_process_cache.fork()), &graph.unwrap(), None, &mut Vec::new())
        };
        run(AcceptStale).unwrap();
        let (base, full) = {
            let mut worlds = ctx.worlds.lock().unwrap();
            let full = Arc::clone(&worlds.fulls[0]);
            let base = Arc::clone(&worlds.bases[0]);
            assert!(base.cyclic.is_some());
            assert!(worlds.find_longest_prefix(&Some(dir.clone()), Exact, &full.modules).is_none());
            assert!(worlds.find_longest_prefix(&None, AcceptStale, &full.modules).is_none());
            (base, full)
        };
        // An exact resident hit must neither replay nor republish the leaf.
        std::fs::rename(dir.join("decl-records"), dir.join("saved")).unwrap();
        run(AcceptStale).unwrap();
        assert!(!dir.join("decl-records").exists());
        assert!(Arc::ptr_eq(&ctx.worlds.lock().unwrap().fulls[0], &full));
        write("client", "import left;\ntheorem again(): one() = 1 { refl }\n");
        run(AcceptStale).unwrap();
        assert_eq!(std::fs::read_dir(dir.join("decl-records")).unwrap()
            .flatten().filter(|e| e.file_name().to_string_lossy().starts_with("latest-")).count(), 1);
        assert!(Arc::ptr_eq(&ctx.worlds.lock().unwrap().bases[0], &base));
        // Same import graph, changed transitive input. A failed edit can
        // publish its checked dependencies but never the failed client.
        write("right", "import left;\nfn next(n: Nat) → Nat { n }\n");
        assert!(run(AcceptStale).err().unwrap().contains("client.hthr"));
        let mut worlds = ctx.worlds.lock().unwrap();
        assert_eq!(worlds.fulls.len(), 2);
        worlds.invalidate_scope(&Some(dir.clone()));
        assert_eq!(worlds.stats(), (0, 0, 0, 0));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn native_batch_keys_bind_the_source_profile_and_import_edges() {
        let mut graph = loader::Graph {
            modules: ["a", "b", "c"].map(|name| loader::Module {
                name: name.into(), path: PathBuf::new(), src: String::new(),
            }).to_vec(),
            imports: vec![vec![1], vec![0], vec![0]],
            raw_imports: vec![Vec::new(); 3],
        };
        let mut profiles = [LintProfile::Default; 3];
        let key = |g: &loader::Graph, p: &[LintProfile]| {
            let hashes: Vec<_> = g.modules.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect();
            native_batch_key(g, p, &hashes, &[0, 1])
        };
        let original = key(&graph, &profiles);
        graph.modules[2].src.push('x');
        assert_eq!(original, key(&graph, &profiles));
        graph.modules[1].src.push('x');
        assert_ne!(original, key(&graph, &profiles));
        graph.modules[1].src.clear();
        graph.imports[0].clear();
        assert_ne!(original, key(&graph, &profiles));
        graph.imports[0].push(1);
        profiles[0] = LintProfile::Stdlib;
        assert_ne!(original, key(&graph, &profiles));
    }

    #[test]
    fn native_scc_keys_follow_transitive_inputs_in_load_order() {
        let mut graph = loader::Graph {
            modules: ["a", "b", "left", "right", "support", "user"].map(|name| loader::Module {
                name: name.into(), path: PathBuf::new(), src: String::new(),
            }).to_vec(),
            imports: vec![vec![], vec![], vec![0, 3], vec![1, 2], vec![2], vec![2]],
            raw_imports: vec![Vec::new(); 6],
        };
        let profiles = [LintProfile::Default; 6];
        let keys = |g: &loader::Graph, order: &[usize]| {
            let hashes: Vec<_> = g.modules.iter().map(|m| heather_cache::sha256::sha256(m.src.as_bytes())).collect();
            let batch = |ids: &[usize]| native_batch_key(g, &profiles, &hashes, ids);
            let suffix: &[&[usize]] = &[&[2, 3], &[4], &[5]];
            let batches = suffix.iter().map(|s| batch(s)).collect::<Vec<_>>();
            let all = native_scc_keys(g, order, suffix, &batches, 0, batch);
            assert_eq!(all[2..], native_scc_keys(g, order, suffix, &batches, 2, batch));
            all
        };
        let original = keys(&graph, &[0, 1]);
        assert_ne!(original[2], keys(&graph, &[1, 0])[2]);
        graph.modules[4].src.push('x');
        let support = keys(&graph, &[0, 1]);
        assert_ne!(original[1], support[1]);
        assert_eq!(original[2], support[2]);
        // A generator in user might read b through right without any
        // reference to b surviving in the generated declaration.
        graph.modules[1].src.push('x');
        assert_ne!(original[2], keys(&graph, &[0, 1])[2]);
        graph.modules[1].src.clear();
        graph.imports[5].push(4);
        assert_ne!(original[2], keys(&graph, &[0, 1])[2]);
    }

    #[test]
    fn native_scc_reuses_source_across_support_edits_but_checks_import_edits() {
        use heather_cache::decl_cache::{DeclRecordCache, SccId};
        let dir = std::env::temp_dir().join(format!("heather-native-scc-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, src: &str| std::fs::write(dir.join(format!("{name}.hthr")), src).unwrap();
        write("left", "import right;\nfn one() → Nat { next(0) }\n");
        write("right", "import left;\nfn next(n: Nat) → Nat { Succ(n) }\n");
        write("support", "import left;\nfn extra() → Nat { one() }\n");
        write("program", "import left;\nfn result() → Nat { one() }\ntheorem ok(): result() = 1 { refl }\n");
        let run = || {
            let (cg, _) = loader::load_extra_then_cyclic(
                &dir.join("program.hthr"), std::slice::from_ref(&dir), &["support"],
            ).map_err(|e| e.msg).unwrap();
            load_cyclic_modules(None, Some(&dir), ImageFreshness::Exact, Some(1),
                Arc::new(heather_cache::Cache::in_process()), &cg, None, &mut Vec::new())
        };
        run().unwrap();
        // Fresh or incremental elaboration publishes latest. Leave only
        // exact bundles so a silent fallback would recreate this file.
        let cache = DeclRecordCache::new(&dir);
        let id = SccId::compute(&[("program", "", LintProfile::Default)]);
        assert!(cache.load_latest(id, ImageFreshness::Exact).is_some());
        for entry in std::fs::read_dir(dir.join("decl-records")).unwrap() {
            let entry = entry.unwrap();
            if entry.file_name().to_string_lossy().starts_with("latest-") {
                std::fs::remove_file(entry.path()).unwrap();
            }
        }
        write("support", "import left;\nfn extra() → Nat { one() }\nfn more() → Nat { 42 }\n");
        run().unwrap().elab_module_source("client",
            "import program;\ntheorem valid(): result() = 1 { refl }\n").unwrap();
        assert!(cache.load_latest(id, ImageFreshness::Exact).is_none());
        write("right", "import left;\nfn next(n: Nat) → Nat { n }\n");
        assert!(run().err().unwrap().contains("program.hthr"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn native_replays_across_private_edits_but_rechecks_actual_readers() {
        use heather_cache::decl_cache::{DeclRecordCache, SccId};
        let dir = std::env::temp_dir().join(format!("heather-native-private-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let write = |name: &str, src: &str| std::fs::write(dir.join(format!("{name}.hthr")), src).unwrap();
        write("left", "import right;\nfn one() → Nat { next(0) }\n");
        write("program", "import left;\nfn result() → Nat { one() }\ntheorem ok(): result() = 1 { refl }\n");
        let run = |spare: u32, body: &str| {
            write("right", &format!("import left;\npriv fn spare() → Nat {{ {spare} }}\n\
                priv fn step(n: Nat) → Nat {{ {body} }}\nfn next(n: Nat) → Nat {{ step(n) }}\n"));
            let (cg, _) = loader::load_extra_then_cyclic(
                &dir.join("program.hthr"), std::slice::from_ref(&dir), &[],
            ).map_err(|e| e.msg).unwrap();
            load_cyclic_modules(None, Some(&dir), ImageFreshness::Exact, Some(1),
                Arc::new(heather_cache::Cache::in_process()), &cg, None, &mut Vec::new())
        };
        run(4, "Succ(n)").unwrap();
        let cache = DeclRecordCache::new(&dir);
        let id = SccId::compute(&[("program", "", LintProfile::Default)]);
        assert!(cache.load_latest(id, ImageFreshness::Exact).is_some());
        for entry in std::fs::read_dir(dir.join("decl-records")).unwrap() {
            let entry = entry.unwrap();
            if entry.file_name().to_string_lossy().starts_with("latest-") {
                std::fs::remove_file(entry.path()).unwrap();
            }
        }
        // The full transitive key changed. Only the guarded candidate can
        // serve this program without a new capture and latest publication.
        run(5, "Succ(n)").unwrap();
        assert!(cache.load_latest(id, ImageFreshness::Exact).is_none());
        // Same names, scopes and signatures again, but the private helper
        // under the theorem's dependency has changed its result.
        assert!(run(5, "n").err().unwrap().contains("program.hthr"));
        let _ = std::fs::remove_dir_all(&dir);
    }

    // The exported label is defined exactly once, wherever the entry
    // function falls: at the start (a function that calls nothing; the
    // label was written twice there until `crates/linked` assembled one)
    // and after its callees.
    #[test]
    fn the_exported_label_is_defined_once() {
        let bytes: Vec<u8> = (0..30).collect();
        for entry in [0, 13, 24] {
            let signature = heather_cli::linked::Signature { kinds: vec![heather_cli::linked::Kind::Word], stack: 72, results: 1 };
            let text = program_assembly(&[("f".to_string(), signature.clone(), entry)], &bytes, "");
            assert_eq!(heather_cli::linked::Signature::read(&text, "f"), Ok(signature));
            let lines: Vec<&str> = text.lines().collect();
            assert_eq!(lines.iter().filter(|line| **line == "f:").count(), 1, "entry {entry}:\n{text}");
            let label = lines.iter().position(|line| *line == "f:").unwrap();
            let count = |lines: &[&str]| lines.iter().filter(|line| line.trim_start().starts_with(".byte"))
                .map(|line| line.split(',').count()).sum::<usize>();
            assert_eq!(count(&lines[..label]), entry, "bytes before the label, entry {entry}");
            assert_eq!(count(&lines[label..]), bytes.len() - entry, "bytes from the label, entry {entry}");
        }
    }

    // A program with several entries: each symbol is global, stated with
    // its own signature, and defined once at its own offset, whatever order
    // the entries are named in; the bytes are the program's, in order.
    #[test]
    fn every_entry_has_its_label() {
        use heather_cli::linked::{Kind, Signature};
        let bytes: Vec<u8> = (0..40).collect();
        let exported = [("root".to_string(), Signature { kinds: vec![Kind::Span, Kind::Word], stack: 216, results: 1 }, 25),
            ("late".to_string(), Signature { kinds: vec![Kind::Word], stack: 144, results: 1 }, 13),
            ("first".to_string(), Signature { kinds: vec![], stack: 72, results: 1 }, 0)];
        let text = program_assembly(&exported, &bytes, "");
        let lines: Vec<&str> = text.lines().collect();
        let count = |lines: &[&str]| lines.iter().filter(|line| line.trim_start().starts_with(".byte"))
            .map(|line| line.split(',').count()).sum::<usize>();
        for (symbol, signature, entry) in &exported {
            assert_eq!(Signature::read(&text, symbol).as_ref(), Ok(signature), "{symbol}");
            assert_eq!(lines.iter().filter(|line| **line == format!(".globl {symbol}")).count(), 1, "{symbol}:\n{text}");
            let label = format!("{symbol}:");
            assert_eq!(lines.iter().filter(|line| **line == label).count(), 1, "{symbol}:\n{text}");
            let at = lines.iter().position(|line| *line == label).unwrap();
            assert_eq!(count(&lines[..at]), *entry, "bytes before `{symbol}`");
        }
        assert_eq!(lines.iter().filter(|line| **line == "root_program:").count(), 1, "{text}");
        let stated: Vec<u8> = lines.iter().filter_map(|line| line.trim_start().strip_prefix(".byte "))
            .flat_map(|line| line.split(", ").map(|byte| u8::from_str_radix(byte.trim_start_matches("0x"), 16).unwrap())).collect();
        assert_eq!(stated, bytes);
    }

    #[test]
    fn cert_and_memo_vouchers_isolate_exact_from_accept_stale() {
        use heather_elab::gate::KernelGate;
        let keys = vec![("m".to_string(), [7u8; 32])];
        let exact_cert = cert_voucher_keys(ImageFreshness::Exact, &keys, "c_mod", "theorem t(): True { trivial }");
        let stale_cert = cert_voucher_keys(ImageFreshness::AcceptStale, &keys, "c_mod", "theorem t(): True { trivial }");
        assert!(exact_cert.1.is_none());
        assert_eq!(stale_cert.1, Some(exact_cert.0));
        assert_ne!(exact_cert.0, stale_cert.0);

        // An AcceptStale voucher satisfies AcceptStale, never Exact.
        let gate_stale = heather_cache::Cache::in_process();
        gate_stale.replay_accepted(&stale_cert.0);
        assert!(admits_voucher(&gate_stale, stale_cert));
        assert!(!admits_voucher(&gate_stale, exact_cert));

        // An Exact voucher satisfies both Exact and AcceptStale.
        let gate_exact = heather_cache::Cache::in_process();
        gate_exact.replay_accepted(&exact_cert.0);
        assert!(admits_voucher(&gate_exact, exact_cert));
        assert!(admits_voucher(&gate_exact, stale_cert));

        // Same isolation for compile-x86 output memos.
        let exact_memo = x86_memo_voucher_keys(ImageFreshness::Exact, &keys, "c_mod", "cert", "asm", b"exp");
        let stale_memo = x86_memo_voucher_keys(ImageFreshness::AcceptStale, &keys, "c_mod", "cert", "asm", b"exp");
        assert_ne!(exact_memo.0, stale_memo.0);
        assert_eq!(stale_memo.1, Some(exact_memo.0));
        gate_stale.replay_accepted(&stale_memo.0);
        assert!(admits_voucher(&gate_stale, stale_memo));
        assert!(!admits_voucher(&gate_stale, exact_memo));
        gate_exact.replay_accepted(&exact_memo.0);
        assert!(admits_voucher(&gate_exact, exact_memo));
        assert!(admits_voucher(&gate_exact, stale_memo));
    }

    #[test]
    fn the_bundled_library_checks() {
        let cache_dir = heather_cli::showcase::native_test_images();
        let (verdicts, _) = heather_cache::Cache::open(cache_dir.clone());
        let verdicts = Arc::new(verdicts);
        let freshness = if std::env::var("HEATHER_SEMANTIC_IMAGES").as_deref() == Ok("accept-stale") {
            heather_cache::module_image::ImageFreshness::AcceptStale
        } else {
            heather_cache::module_image::ImageFreshness::Exact
        };
        let root = heather_cli::showcase::repo_root();
        let support = support::load_support(&root, None, false)
            .expect("repo native support library");
        let search = vec![support.root.join("std"), support.root.clone()];
        let root_paths: Vec<PathBuf> = support
            .modules
            .iter()
            .map(|m| root.join(&m.path))
            .collect();
        let root_refs: Vec<&Path> = root_paths.iter().map(PathBuf::as_path).collect();
        let cg = loader::load_cyclic_graph(&root_refs, &search)
            .unwrap_or_else(|e| panic!("bundled library cyclic graph: {}", e.msg));
        let stdlib_dir = support.root.join("std").canonicalize().ok();
        let mut stderr = std::io::stderr();
        load_cyclic_modules(
            None,
            Some(&cache_dir),
            freshness,
            None,
            Arc::clone(&verdicts) as Arc<dyn heather_elab::gate::KernelGate>,
            &cg,
            stdlib_dir.as_deref(),
            &mut stderr,
        )
        .expect("bundled native support library checks");
        let _ = verdicts.save();
    }
}
