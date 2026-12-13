//! Persistent content-addressed cache for relocatable `DeclRecord` bundles
//! (`docs/language/package-order-independence-design.md` §8, Stage 2).
//!
//! Stores cyclic SCC bundles (and individual relocatable `DeclRecord`s) under
//! `<cache_dir>/decl-records/`:
//! - Exact SCC key (`<exact_hex>.hscc`): byte-identical SCC + upstream world,
//!   replayed directly via [`replay_exact_scc`] with zero parsing/elaboration
//!   and full verdict-store vouching.
//! - Latest SCC bundle (`latest-<scc_id_hex>.hscc`): loaded on an exact miss
//!   (e.g. one theorem or function edited inside a cyclic SCC) to power
//!   [`IncrementalDeclProvider`], replaying every unchanged item whose
//!   Merkle dependency hashes and static name/registry fingerprint still match.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use heather_elab::{
    CyclicElabOutcome, DeclRecord, DeclReplayProvider, Elaborator, LintProfile,
    ModuleImageLimits, ModuleReplayError, Scope, Warning, decode_decl_records, decode_scopes,
    encode_decl_records, encode_scopes, image_format,
};

use crate::merkle::{DigestMemo, Hash, PrefixSlot, materialize_slots};
use crate::module_image::{
    ImageFreshness, ModuleCacheKey, SemanticsIdentity, decode_warnings, encode_warnings,
};
use crate::sha256::{Sha256, hex, sha256};

const MAGIC: &[u8; 8] = b"HTHSCC\0\x01";
const CLEAN_STAMP_MAGIC: &[u8; 8] = b"HTHCLN\0\x01";
const CLEAN_STAMP_LEN: usize = 8 + 32 + 32 + 32 + 32;
const DOMAIN_EXACT_KEY: &[u8] = b"heather/scc-exact-key/1\0";
const DOMAIN_SCC_ID: &[u8] = b"heather/scc-id/1\0";
const DOMAIN_WORLD_DIGEST: &[u8] = b"heather/scc-world-digest/1\0";
const DOMAIN_MODULE_RECORDS: &[u8] = b"heather/decl-module-records/1\0";
const DOMAIN_CLEAN_STAMP_INTERFACE: &[u8] = b"heather/decl-clean-stamp-interface/1\0";
const MAX_CACHED_MODULE_RECORDS: usize = 4096;
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

/// One upstream Ψ position referenced by a [`DeclRecord`], paired with its
/// canonical global key (when named) and its Merkle binding interface hash.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DepSlot {
    pub old_abs: usize,
    pub global_key: Option<String>,
    pub hash: Hash,
}

/// Incremental Merkle binding hash index over an [`Elaborator`]'s live Ψ.
#[derive(Default)]
pub struct PsiHashIndex {
    slots: Vec<PrefixSlot>,
    memo: DigestMemo,
    by_hash: BTreeMap<Hash, usize>,
    by_key_and_hash: BTreeMap<(String, Hash), usize>,
}

impl PsiHashIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// Incrementally materialize Merkle hashes for any bindings added to
    /// `elab.psi()` since the last sync, and index them for relocation lookup.
    pub fn sync(&mut self, elab: &Elaborator) {
        let len = elab.psi().bindings.len();
        if self.slots.len() > len {
            // Ψ was rolled back; reset to stay consistent.
            self.slots.clear();
            self.by_hash.clear();
            self.by_key_and_hash.clear();
        }
        let start = self.slots.len();
        if start == len {
            return;
        }
        self.slots.resize(len, PrefixSlot::Uncomputed);
        let seeds: Vec<usize> = (start..len).collect();
        materialize_slots(
            elab.psi(),
            &mut self.slots,
            seeds,
            &mut self.memo,
            &|at| elab.is_assumption_at(at),
        );
        for pos in start..len {
            if let Some(h) = self.slots[pos].to_option() {
                self.by_hash.entry(h).or_insert(pos);
                if let Some(key) = elab.global_key_at(pos) {
                    self.by_key_and_hash
                        .entry((key.to_string(), h))
                        .or_insert(pos);
                }
            }
        }
    }

    /// Merkle interface hash of Ψ binding at `pos`, if materialized and non-poisoned.
    pub fn hash_at(&self, pos: usize) -> Option<Hash> {
        self.slots.get(pos).copied().and_then(PrefixSlot::to_option)
    }

    /// Find the Ψ position in the current world matching `slot`.
    pub fn find_counterpart(&self, slot: &DepSlot) -> Option<usize> {
        if let Some(key) = &slot.global_key
            && let Some(&pos) = self.by_key_and_hash.get(&(key.clone(), slot.hash))
        {
            return Some(pos);
        }
        self.by_hash.get(&slot.hash).copied()
    }

    /// Deterministic digest of all binding hashes currently in `elab.psi()`
    /// (used to key an SCC's upstream dependency world).
    pub fn world_digest(&mut self, elab: &Elaborator) -> Hash {
        self.sync(elab);
        let mut h = Sha256::new();
        h.update(DOMAIN_WORLD_DIGEST);
        h.update(&(self.slots.len() as u64).to_le_bytes());
        for (pos, slot) in self.slots.iter().enumerate() {
            match slot.to_option() {
                Some(bh) => {
                    h.update(&[1]);
                    h.update(&bh);
                }
                None => h.update(&[0]),
            }
            if let Some(key) = elab.global_key_at(pos) {
                h.update(&[1]);
                h.update(&(key.len() as u32).to_le_bytes());
                h.update(key.as_bytes());
            } else {
                h.update(&[0]);
            }
        }
        h.finish()
    }
}

/// Content-addressed key for an exact cyclic SCC build.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SccCacheKey(pub [u8; 32]);

/// Stable identifier of a cyclic SCC's member module names (independent of source
/// edits), used to locate the previous bundle for incremental declaration replay.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SccId(pub [u8; 32]);

impl SccId {
    pub fn compute(modules: &[(&str, &str, LintProfile)]) -> Self {
        let mut names: Vec<&str> = modules.iter().map(|&(n, _, _)| n).collect();
        names.sort_unstable();
        let mut h = Sha256::new();
        h.update(DOMAIN_SCC_ID);
        h.update(&(names.len() as u64).to_le_bytes());
        for n in names {
            h.update(&(n.len() as u64).to_le_bytes());
            h.update(n.as_bytes());
        }
        Self(h.finish())
    }
}

impl SccCacheKey {
    pub fn compute(
        modules: &[(&str, &str, LintProfile)],
        upstream_world_digest: &Hash,
        review_lints: bool,
        meaning_check: bool,
    ) -> Self {
        let mut h = Sha256::new();
        h.update(DOMAIN_EXACT_KEY);
        h.update(&image_format());
        h.update(upstream_world_digest);
        h.update(&[u8::from(review_lints), u8::from(meaning_check)]);
        h.update(&(modules.len() as u64).to_le_bytes());
        for &(name, src, profile) in modules {
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&sha256(src.as_bytes()));
            h.update(&[lint_profile_tag(profile)]);
        }
        Self(h.finish())
    }
}

fn lint_profile_tag(profile: LintProfile) -> u8 {
    match profile {
        LintProfile::Default => 0,
        LintProfile::Stdlib => 1,
    }
}

/// One decoded SCC cache bundle ready for exact replay or incremental lookup.
pub struct LoadedSccBundle {
    pub semantics: SemanticsIdentity,
    pub scopes: Vec<Scope>,
    pub reexport_aliases: Vec<(String, String, String)>,
    pub records: Vec<DeclRecord>,
    pub dep_slots: Vec<Vec<DepSlot>>,
}

/// Persistent on-disk store for [`LoadedSccBundle`]s under `<cache_dir>/decl-records/`.
#[derive(Clone)]
pub struct DeclRecordCache {
    dir: PathBuf,
    limits: ModuleImageLimits,
}

impl DeclRecordCache {
    pub fn new(cache_dir: &Path) -> Self {
        Self {
            dir: cache_dir.join("decl-records"),
            limits: ModuleImageLimits::default(),
        }
    }

    pub fn exact_path(&self, key: SccCacheKey) -> PathBuf {
        self.dir.join(format!("{}.hscc", hex(&key.0)))
    }

    fn latest_path(&self, scc_id: SccId) -> PathBuf {
        self.dir.join(format!("latest-{}.hscc", hex(&scc_id.0)))
    }

    fn module_path(&self, module: &str) -> PathBuf {
        let mut h = Sha256::new();
        h.update(DOMAIN_MODULE_RECORDS);
        h.update(module.as_bytes());
        self.dir.join(format!("mod-{}.hscc", hex(&h.finish())))
    }

    fn clean_stamp_path(&self, key: ModuleCacheKey) -> PathBuf {
        self.dir.join(format!("clean-{}.hsc", hex(&key.bytes())))
    }

    /// Deterministic clean interface hash for a module verified via
    /// demand-first `DeclRecord` replay at `key`.
    pub fn clean_stamp_interface(key: ModuleCacheKey) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(DOMAIN_CLEAN_STAMP_INTERFACE);
        h.update(&key.bytes());
        h.finish()
    }

    /// Persist a lightweight, checksummed clean-module stamp proving that the
    /// module at `key` checked with zero errors and zero expected refusals.
    pub fn save_clean_module_stamp(
        &self,
        key: ModuleCacheKey,
        interface_hash: [u8; 32],
    ) -> std::io::Result<()> {
        let mut buf = [0u8; CLEAN_STAMP_LEN];
        buf[0..8].copy_from_slice(CLEAN_STAMP_MAGIC);
        buf[8..40].copy_from_slice(&key.bytes());
        buf[40..72].copy_from_slice(&SemanticsIdentity::current().bytes());
        buf[72..104].copy_from_slice(&interface_hash);
        let checksum = sha256(&buf[0..104]);
        buf[104..136].copy_from_slice(&checksum);
        std::fs::create_dir_all(&self.dir)?;
        write_atomic(&self.clean_stamp_path(key), &buf)
    }

    /// 136-byte header check returning the clean interface hash recorded for
    /// `key` via demand-first `DeclRecord` replay when it matches `freshness`
    /// and passes SHA-256 integrity verification.
    pub fn peek_clean_module_interface(
        &self,
        key: ModuleCacheKey,
        freshness: ImageFreshness,
    ) -> Option<[u8; 32]> {
        let bytes = std::fs::read(self.clean_stamp_path(key)).ok()?;
        if bytes.len() != CLEAN_STAMP_LEN {
            return None;
        }
        if &bytes[0..8] != CLEAN_STAMP_MAGIC || bytes[8..40] != key.bytes() {
            return None;
        }
        if sha256(&bytes[0..104]) != bytes[104..136] {
            return None;
        }
        if freshness == ImageFreshness::Exact
            && bytes[40..72] != SemanticsIdentity::current().bytes()
        {
            return None;
        }
        let mut iface = [0u8; 32];
        iface.copy_from_slice(&bytes[72..104]);
        Some(iface)
    }

    /// Fast 40-byte header check: whether cached per-declaration records exist
    /// for `module` matching `freshness` (without decoding the bundle body).
    pub fn has_module_records(&self, module: &str, freshness: ImageFreshness) -> bool {
        use std::io::Read as _;
        let mut file = match std::fs::File::open(self.module_path(module)) {
            Ok(f) => f,
            Err(_) => return false,
        };
        let mut head = [0u8; 8 + 32];
        if file.read_exact(&mut head).is_err() {
            return false;
        }
        if &head[..8] != MAGIC {
            return false;
        }
        if freshness == ImageFreshness::Exact
            && head[8..40] != SemanticsIdentity::current().bytes()
        {
            return false;
        }
        true
    }

    /// Load an exact SCC bundle matching `key` and `freshness`.
    pub fn load_exact(
        &self,
        key: SccCacheKey,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        let bundle = self.load_file(&self.exact_path(key))?;
        if freshness == ImageFreshness::Exact && bundle.semantics != SemanticsIdentity::current() {
            return None;
        }
        Some(bundle)
    }

    /// Load the latest bundle saved for `scc_id` (for incremental per-declaration
    /// replay when one file in the SCC was edited).
    pub fn load_latest(
        &self,
        scc_id: SccId,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        let bundle = self.load_file(&self.latest_path(scc_id))?;
        if freshness == ImageFreshness::Exact && bundle.semantics != SemanticsIdentity::current() {
            return None;
        }
        Some(bundle)
    }

    /// Save an elaborated SCC's [`CyclicElabOutcome`] under both `exact_key`
    /// and `scc_id` (atomically via temp-file rename).
    pub fn save(
        &self,
        exact_key: SccCacheKey,
        scc_id: SccId,
        outcome: &CyclicElabOutcome,
        elab: &Elaborator,
        psi_index: &mut PsiHashIndex,
    ) -> std::io::Result<()> {
        psi_index.sync(elab);
        let Some(dep_slots) = compute_dep_slots(&outcome.records, elab, psi_index) else {
            // Unhashable/poisoned dep: skip persisting this bundle cleanly.
            return Ok(());
        };

        let bytes = match encode_bundle(
            SemanticsIdentity::current(),
            &outcome.scopes,
            &outcome.reexport_aliases,
            &outcome.records,
            &dep_slots,
            self.limits,
        ) {
            Some(b) => b,
            None => return Ok(()),
        };

        std::fs::create_dir_all(&self.dir)?;
        write_atomic(&self.exact_path(exact_key), &bytes)?;
        write_atomic(&self.latest_path(scc_id), &bytes)?;
        Ok(())
    }

    /// Save an exact [`CyclicElabOutcome`] under `exact_key` only (used by lazy
    /// ordinary umbrella replay so unchanged re-runs hit with zero parsing or
    /// elaboration).
    pub fn save_exact(
        &self,
        exact_key: SccCacheKey,
        outcome: &CyclicElabOutcome,
        elab: &Elaborator,
        psi_index: &mut PsiHashIndex,
    ) -> std::io::Result<()> {
        psi_index.sync(elab);
        let Some(dep_slots) = compute_dep_slots(&outcome.records, elab, psi_index) else {
            return Ok(());
        };
        let Some(bytes) = encode_bundle(
            SemanticsIdentity::current(),
            &outcome.scopes,
            &outcome.reexport_aliases,
            &outcome.records,
            &dep_slots,
            self.limits,
        ) else {
            return Ok(());
        };
        std::fs::create_dir_all(&self.dir)?;
        write_atomic(&self.exact_path(exact_key), &bytes)?;
        Ok(())
    }

    /// Load previously cached per-declaration records for a single `module`
    /// (for lazy umbrella replay via [`IncrementalDeclProvider::from_bundles`]).
    pub fn load_module_records(
        &self,
        module: &str,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        let bundle = self.load_file(&self.module_path(module))?;
        if freshness == ImageFreshness::Exact && bundle.semantics != SemanticsIdentity::current() {
            return None;
        }
        Some(bundle)
    }

    /// Persist per-module [`DeclRecord`]s captured during demand-driven
    /// elaboration (`elab_modules_on_demand`).
    ///
    /// For modules in `replace_modules` (the checked targets), the stored
    /// records are replaced with this run's records. For upstream modules,
    /// newly demanded records are merged into the module's existing store by
    /// `record.source` so other demanded items from earlier runs/clients remain
    /// cached.
    pub fn save_module_records(
        &self,
        outcome: &CyclicElabOutcome,
        replace_modules: &[&str],
        elab: &Elaborator,
        psi_index: &mut PsiHashIndex,
    ) -> std::io::Result<()> {
        psi_index.sync(elab);
        let mut by_mod: BTreeMap<&str, Vec<(DeclRecord, Vec<DepSlot>)>> = BTreeMap::new();
        for rec in &outcome.records {
            let mut slots = Vec::with_capacity(rec.dep_positions.len());
            let mut ok = true;
            for &old_abs in &rec.dep_positions {
                let Some(hash) = psi_index.hash_at(old_abs) else {
                    ok = false;
                    break;
                };
                let global_key = elab.global_key_at(old_abs).map(str::to_string);
                slots.push(DepSlot { old_abs, global_key, hash });
            }
            if ok {
                by_mod
                    .entry(rec.module.as_str())
                    .or_default()
                    .push((rec.clone(), slots));
            }
        }
        if by_mod.is_empty() {
            return Ok(());
        }
        std::fs::create_dir_all(&self.dir)?;
        let cur_sem = SemanticsIdentity::current();
        for (mod_name, incoming) in by_mod {
            let path = self.module_path(mod_name);
            let replace = replace_modules.contains(&mod_name);
            let (records, dep_slots) = if replace {
                let mut recs = Vec::with_capacity(incoming.len());
                let mut slots = Vec::with_capacity(incoming.len());
                for (r, s) in incoming {
                    recs.push(r);
                    slots.push(s);
                }
                (recs, slots)
            } else {
                let mut merged: BTreeMap<String, (DeclRecord, Vec<DepSlot>)> = BTreeMap::new();
                if let Some(prev) = self.load_file(&path)
                    && prev.semantics == cur_sem
                {
                    for (r, s) in prev.records.into_iter().zip(prev.dep_slots) {
                        merged.insert(r.source.clone(), (r, s));
                    }
                }
                let mut added_or_changed = false;
                for (r, s) in incoming {
                    let unchanged = merged.get(&r.source).is_some_and(|(old_r, old_s)| {
                        old_r.static_fingerprint == r.static_fingerprint && old_s == &s
                    });
                    if !unchanged {
                        added_or_changed = true;
                        merged.insert(r.source.clone(), (r, s));
                    }
                }
                if !added_or_changed && path.exists() {
                    continue;
                }
                let mut recs = Vec::with_capacity(merged.len().min(MAX_CACHED_MODULE_RECORDS));
                let mut slots = Vec::with_capacity(merged.len().min(MAX_CACHED_MODULE_RECORDS));
                for (_, (r, s)) in merged.into_iter().take(MAX_CACHED_MODULE_RECORDS) {
                    recs.push(r);
                    slots.push(s);
                }
                (recs, slots)
            };
            if let Some(bytes) = encode_bundle(
                cur_sem,
                &[],
                &[],
                &records,
                &dep_slots,
                self.limits,
            ) {
                write_atomic(&path, &bytes)?;
            }
        }
        Ok(())
    }

    fn load_file(&self, path: &Path) -> Option<LoadedSccBundle> {
        let bytes = std::fs::read(path).ok()?;
        decode_bundle(&bytes, self.limits)
    }
}

/// Replay a full cached [`LoadedSccBundle`] onto `elab` on an exact SCC hit,
/// with zero source parsing or elaboration and full verdict-store vouching.
pub fn replay_exact_scc(
    elab: &mut Elaborator,
    bundle: &LoadedSccBundle,
    psi_index: &mut PsiHashIndex,
) -> Result<Vec<Vec<Warning>>, ModuleReplayError> {
    elab.replay_scc_records(
        &bundle.scopes,
        &bundle.records,
        &bundle.reexport_aliases,
        |rec_idx, old_abs, live_elab| {
            psi_index.sync(live_elab);
            let slot = bundle.dep_slots[rec_idx]
                .iter()
                .find(|s| s.old_abs == old_abs)?;
            psi_index.find_counterpart(slot)
        },
    )
}

/// Incremental and lazy-umbrella per-declaration [`DeclReplayProvider`] backed
/// by one or more [`LoadedSccBundle`]s and a live [`PsiHashIndex`].
pub struct IncrementalDeclProvider<'a> {
    /// `(module, source_slice)` -> `(bundle_idx, record_idx)`.
    index: BTreeMap<(String, String), (usize, usize)>,
    bundles: Vec<&'a LoadedSccBundle>,
    psi_index: &'a mut PsiHashIndex,
    /// Per-module declaration names forced to elaborate fresh (never served
    /// from cache), used by `heather check --only` demand-cone checking.
    skip_names: BTreeMap<String, BTreeSet<String>>,
}

impl<'a> IncrementalDeclProvider<'a> {
    pub fn new(bundle: &'a LoadedSccBundle, psi_index: &'a mut PsiHashIndex) -> Self {
        Self::from_bundles(vec![bundle], psi_index)
    }

    pub fn from_bundles(
        bundles: Vec<&'a LoadedSccBundle>,
        psi_index: &'a mut PsiHashIndex,
    ) -> Self {
        let mut index = BTreeMap::new();
        for (b_idx, bundle) in bundles.iter().enumerate() {
            for (r_idx, rec) in bundle.records.iter().enumerate() {
                index.insert((rec.module.clone(), rec.source.clone()), (b_idx, r_idx));
            }
        }
        Self {
            index,
            bundles,
            psi_index,
            skip_names: BTreeMap::new(),
        }
    }

    /// Force declarations matching `(module, name)` in `skip` to elaborate
    /// fresh instead of replaying from cached [`DeclRecord`]s.
    pub fn with_skip_names(mut self, skip: BTreeMap<String, BTreeSet<String>>) -> Self {
        self.skip_names = skip;
        self
    }
}

fn slice_matches_any_name(source_slice: &str, names: &BTreeSet<String>) -> bool {
    let rest = source_slice
        .strip_prefix("pkg\0")
        .or_else(|| source_slice.strip_prefix("priv\0"))
        .unwrap_or(source_slice);
    let names_part = rest.split('\0').next().unwrap_or("");
    names_part.split('\n').any(|n| names.contains(n))
}

impl DeclReplayProvider for IncrementalDeclProvider<'_> {
    fn lookup(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
    ) -> Option<(DeclRecord, BTreeMap<usize, usize>)> {
        if let Some(names) = self.skip_names.get(module)
            && slice_matches_any_name(source_slice, names)
        {
            return None;
        }
        let &(b_idx, rec_idx) = self
            .index
            .get(&(module.to_string(), source_slice.to_string()))?;
        let bundle = self.bundles[b_idx];
        let rec = &bundle.records[rec_idx];
        // Verify static name/registry fingerprint matches identically so new
        // shadowing declarations or ambient registry additions invalidate cleanly.
        let cur_fp = elab.item_static_fingerprint(module, source_slice);
        if cur_fp != rec.static_fingerprint {
            return None;
        }
        self.psi_index.sync(elab);
        let mut dep_map = BTreeMap::new();
        for slot in &bundle.dep_slots[rec_idx] {
            let new_abs = self.psi_index.find_counterpart(slot)?;
            dep_map.insert(slot.old_abs, new_abs);
        }
        Some((rec.clone(), dep_map))
    }
}

fn compute_dep_slots(
    records: &[DeclRecord],
    elab: &Elaborator,
    psi_index: &PsiHashIndex,
) -> Option<Vec<Vec<DepSlot>>> {
    let mut dep_slots: Vec<Vec<DepSlot>> = Vec::with_capacity(records.len());
    for rec in records {
        let mut slots = Vec::with_capacity(rec.dep_positions.len());
        for &old_abs in &rec.dep_positions {
            let hash = psi_index.hash_at(old_abs)?;
            let global_key = elab.global_key_at(old_abs).map(str::to_string);
            slots.push(DepSlot { old_abs, global_key, hash });
        }
        dep_slots.push(slots);
    }
    Some(dep_slots)
}

fn write_atomic(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    let n = TEMP_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = path.with_extension(format!("hscc.tmp.{}.{}", std::process::id(), n));
    std::fs::write(&tmp, bytes)?;
    if let Err(e) = std::fs::rename(&tmp, path) {
        let _ = std::fs::remove_file(&tmp);
        return Err(e);
    }
    Ok(())
}

fn encode_bundle(
    semantics: SemanticsIdentity,
    scopes: &[Scope],
    reexport_aliases: &[(String, String, String)],
    records: &[DeclRecord],
    dep_slots: &[Vec<DepSlot>],
    limits: ModuleImageLimits,
) -> Option<Vec<u8>> {
    let scopes_bytes = encode_scopes(scopes);
    let records_bytes = encode_decl_records(records);

    let mut out = Vec::with_capacity(scopes_bytes.len() + records_bytes.len() + 256);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&semantics.bytes());

    let put_bytes = |buf: &mut Vec<u8>, b: &[u8]| {
        buf.extend_from_slice(&(b.len() as u64).to_le_bytes());
        buf.extend_from_slice(b);
    };
    let put_str = |buf: &mut Vec<u8>, s: &str| put_bytes(buf, s.as_bytes());

    put_bytes(&mut out, &scopes_bytes);
    out.extend_from_slice(&(reexport_aliases.len() as u64).to_le_bytes());
    for (f, o, n) in reexport_aliases {
        put_str(&mut out, f);
        put_str(&mut out, o);
        put_str(&mut out, n);
    }
    put_bytes(&mut out, &records_bytes);

    // Dep slots per record
    out.extend_from_slice(&(dep_slots.len() as u64).to_le_bytes());
    for slots in dep_slots {
        out.extend_from_slice(&(slots.len() as u64).to_le_bytes());
        for s in slots {
            out.extend_from_slice(&(s.old_abs as u64).to_le_bytes());
            match &s.global_key {
                Some(k) => {
                    out.push(1);
                    put_str(&mut out, k);
                }
                None => out.push(0),
            }
            out.extend_from_slice(&s.hash);
        }
    }

    // Warnings per record
    out.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for rec in records {
        let mut wbytes = Vec::new();
        encode_warnings(&mut wbytes, &rec.warnings, limits).ok()?;
        out.extend_from_slice(&(rec.warnings.len() as u64).to_le_bytes());
        put_bytes(&mut out, &wbytes);
    }

    let checksum = sha256(&out);
    out.extend_from_slice(&checksum);
    Some(out)
}

fn decode_bundle(bytes: &[u8], limits: ModuleImageLimits) -> Option<LoadedSccBundle> {
    if bytes.len() < MAGIC.len() + 32 + 32 || bytes.len() > limits.max_bytes {
        return None;
    }
    let body_len = bytes.len() - 32;
    if sha256(&bytes[..body_len]) != bytes[body_len..] {
        return None;
    }
    let body = &bytes[..body_len];
    let mut at = 0usize;
    let take = |at: &mut usize, n: usize| -> Option<&[u8]> {
        let end = at.checked_add(n)?;
        if end > body.len() {
            return None;
        }
        let s = &body[*at..end];
        *at = end;
        Some(s)
    };
    let get_u64 = |at: &mut usize| -> Option<usize> {
        let b = take(at, 8)?;
        usize::try_from(u64::from_le_bytes(b.try_into().ok()?)).ok()
    };
    let get_bytes = |at: &mut usize| -> Option<&[u8]> {
        let len = get_u64(at)?;
        take(at, len)
    };
    let get_str = |at: &mut usize| -> Option<String> {
        std::str::from_utf8(get_bytes(at)?).ok().map(str::to_string)
    };

    if take(&mut at, MAGIC.len())? != MAGIC {
        return None;
    }
    let sem_bytes: [u8; 32] = take(&mut at, 32)?.try_into().ok()?;
    let semantics = SemanticsIdentity::from_bytes(sem_bytes);

    let scopes_bytes = get_bytes(&mut at)?;
    let scopes = decode_scopes(scopes_bytes, limits).ok()?;

    let alias_count = get_u64(&mut at)?;
    let mut reexport_aliases = Vec::with_capacity(alias_count.min(1024));
    for _ in 0..alias_count {
        reexport_aliases.push((get_str(&mut at)?, get_str(&mut at)?, get_str(&mut at)?));
    }

    let records_bytes = get_bytes(&mut at)?;
    let mut records = decode_decl_records(records_bytes, limits).ok()?;

    let ds_count = get_u64(&mut at)?;
    if ds_count != records.len() {
        return None;
    }
    let mut dep_slots = Vec::with_capacity(ds_count);
    for _ in 0..ds_count {
        let n = get_u64(&mut at)?;
        let mut slots = Vec::with_capacity(n.min(1024));
        for _ in 0..n {
            let old_abs = get_u64(&mut at)?;
            let has_key = take(&mut at, 1)?[0];
            let global_key = match has_key {
                0 => None,
                1 => Some(get_str(&mut at)?),
                _ => return None,
            };
            let hash: [u8; 32] = take(&mut at, 32)?.try_into().ok()?;
            slots.push(DepSlot { old_abs, global_key, hash });
        }
        dep_slots.push(slots);
    }

    let w_rec_count = get_u64(&mut at)?;
    if w_rec_count != records.len() {
        return None;
    }
    for rec in &mut records {
        let wcount = get_u64(&mut at)?;
        let wbytes = get_bytes(&mut at)?;
        if wcount > 0 {
            rec.warnings = decode_warnings(wbytes, wcount, usize::MAX, limits).ok()?;
        }
    }

    if at != body.len() {
        return None;
    }
    Some(LoadedSccBundle {
        semantics,
        scopes,
        reexport_aliases,
        records,
        dep_slots,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    const M_NAT: &str = r#"
import m_list;
import m_algebra;
inductive MNat { MZero, MSucc(MNat) }
fn mnat_is_zero(n: MNat) -> Nat { match n { MZero => 1, MSucc(_) => 0 } }
instance MCmp<MNat> { is_base := mnat_is_zero }
theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }
"#;

    const M_LIST: &str = r#"
import m_nat;
import m_algebra;
inductive MList { MNil, MCons(MNat, MList) }
fn mlist_len(xs: MList) -> MNat { match xs { MNil => MZero, MCons(_, t) => MSucc(mlist_len(t)) } }
theorem check_cmp_from_list(): check_base<MNat>(MZero) = 1 { refl }
"#;

    const M_ALGEBRA: &str = r#"
import m_nat;
class MCmp<A> { is_base: A -> Nat }
fn check_base<A>(x: A, c: MCmp<A> := infer) -> Nat { c.is_base(x) }
theorem zero_base(): check_base<MNat>(MZero) = 1 { refl }
"#;

    #[test]
    fn cyclic_scc_persists_replays_exact_and_replays_incrementally_on_edit() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-decl-cache-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DeclRecordCache::new(&dir);

        let specs = [
            ("m_nat", M_NAT, LintProfile::Default),
            ("m_list", M_LIST, LintProfile::Default),
            ("m_algebra", M_ALGEBRA, LintProfile::Default),
        ];

        // 1. Cold run: elaborate, capture DeclRecords, and persist.
        let mut elab1 = Elaborator::with_prelude().expect("prelude");
        let mut psi1 = PsiHashIndex::new();
        let upstream = psi1.world_digest(&elab1);
        let exact_key = SccCacheKey::compute(&specs, &upstream, false, false);
        let scc_id = SccId::compute(&specs);
        let outcome1 = elab1
            .elab_cyclic_modules_cached(&specs, None, true)
            .unwrap_or_else(|(i, e)| panic!("cold failed at {i}: {e}"));
        assert_eq!(outcome1.replayed_items, 0);
        assert!(outcome1.elaborated_items >= 9);
        assert_eq!(outcome1.records.len(), outcome1.elaborated_items);
        cache
            .save(exact_key, scc_id, &outcome1, &elab1, &mut psi1)
            .expect("save bundle");

        // 2. Warm exact hit: replay the entire SCC with zero parsing/elaboration.
        let loaded = cache
            .load_exact(exact_key, ImageFreshness::Exact)
            .expect("exact hit");
        let mut elab2 = Elaborator::with_prelude().expect("prelude");
        let mut psi2 = PsiHashIndex::new();
        let warns2 = replay_exact_scc(&mut elab2, &loaded, &mut psi2).expect("exact replay");
        assert_eq!(warns2.len(), 3);
        // Verify downstream client checks cleanly over the replayed cyclic SCC.
        elab2
            .elab_module_source(
                "client",
                "import m_nat;\nimport m_list;\ntheorem ok(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }\n",
            )
            .expect("client over exact replayed SCC");

        // 3. Incremental edit: modify ONLY one theorem in `m_nat`, keeping everything else unchanged.
        let m_nat_edited = M_NAT.replace(
            "theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }",
            "theorem empty_is_zero(): mnat_is_zero(mlist_len(MNil)) = 1 { sym(refl) }",
        );
        let edited_specs = [
            ("m_nat", m_nat_edited.as_str(), LintProfile::Default),
            ("m_list", M_LIST, LintProfile::Default),
            ("m_algebra", M_ALGEBRA, LintProfile::Default),
        ];
        let edited_key = SccCacheKey::compute(&edited_specs, &upstream, false, false);
        assert!(cache.load_exact(edited_key, ImageFreshness::Exact).is_none());
        let prev = cache
            .load_latest(scc_id, ImageFreshness::Exact)
            .expect("latest bundle");

        let mut elab3 = Elaborator::with_prelude().expect("prelude");
        let mut psi3 = PsiHashIndex::new();
        let mut provider = IncrementalDeclProvider::new(&prev, &mut psi3);
        let outcome3 = elab3
            .elab_cyclic_modules_cached(&edited_specs, Some(&mut provider), true)
            .unwrap_or_else(|(i, e)| panic!("incremental failed at {i}: {e}"));
        assert_eq!(
            outcome3.elaborated_items, 1,
            "expected only the 1 edited theorem to elaborate, got elaborated={} replayed={}",
            outcome3.elaborated_items, outcome3.replayed_items
        );
        assert_eq!(
            outcome3.replayed_items,
            outcome1.elaborated_items - 1,
            "expected every other declaration across all 3 cyclic files to replay from DeclRecord"
        );
        elab3
            .elab_module_source(
                "client",
                "import m_nat;\nimport m_list;\ntheorem ok(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }\n",
            )
            .expect("client over incrementally replayed SCC");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lazy_umbrella_replay_materializes_only_demanded_declarations() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-lazy-umbrella-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DeclRecordCache::new(&dir);

        let leaf_a = r#"
inductive TagA { MkA(Nat) }
fn get_a(x: TagA) -> Nat { match x { MkA(n) => n } }
fn unused_a1() -> Nat { 11 }
fn unused_a2() -> Nat { 12 }
theorem unused_thm_a(): unused_a1() = 11 { refl }
"#;
        let leaf_b = r#"
inductive TagB { MkB(Nat) }
fn get_b(x: TagB) -> Nat { match x { MkB(n) => n } }
fn unused_b1() -> Nat { 21 }
theorem unused_thm_b(): unused_b1() = 21 { refl }
"#;
        let leaf_c = r#"
inductive TagC { MkC(Nat) }
fn get_c(x: TagC) -> Nat { match x { MkC(n) => n } }
theorem unused_thm_c(): get_c(MkC(3)) = 3 { refl }
"#;
        let umbrella = "export import leaf_a;\nexport import leaf_b;\nexport import leaf_c;\n";
        let client = "import umbrella;\ntheorem use_one(): get_a(MkA(5)) = 5 { refl }\n";

        // 1. Pre-populate DeclRecord cache for the umbrella closure (12 items across 4 modules).
        let umbrella_specs = [
            ("leaf_a", leaf_a, LintProfile::Default),
            ("leaf_b", leaf_b, LintProfile::Default),
            ("leaf_c", leaf_c, LintProfile::Default),
            ("umbrella", umbrella, LintProfile::Default),
        ];
        let mut warm_elab = Elaborator::with_prelude().expect("prelude");
        let mut warm_psi = PsiHashIndex::new();
        let upstream = warm_psi.world_digest(&warm_elab);
        let umb_key = SccCacheKey::compute(&umbrella_specs, &upstream, false, false);
        let umb_id = SccId::compute(&umbrella_specs);
        let umb_out = warm_elab
            .elab_cyclic_modules_cached(&umbrella_specs, None, true)
            .unwrap_or_else(|(i, e)| panic!("umbrella failed at {i}: {e}"));
        assert_eq!(umb_out.elaborated_items, 12);
        cache
            .save(umb_key, umb_id, &umb_out, &warm_elab, &mut warm_psi)
            .expect("save umbrella");

        // 2. Check an edited client importing `umbrella` on demand: ONLY `TagA` and `get_a`
        //    should be replayed from `DeclRecord`, and ONLY `use_one` elaborated!
        let loaded_umb = cache
            .load_exact(umb_key, ImageFreshness::Exact)
            .expect("load umbrella");
        let mut client_elab = Elaborator::with_prelude().expect("prelude");
        let mut client_psi = PsiHashIndex::new();
        let mut prov = IncrementalDeclProvider::from_bundles(vec![&loaded_umb], &mut client_psi);
        let all_specs = [
            ("leaf_a", leaf_a, LintProfile::Default),
            ("leaf_b", leaf_b, LintProfile::Default),
            ("leaf_c", leaf_c, LintProfile::Default),
            ("umbrella", umbrella, LintProfile::Default),
            ("client", client, LintProfile::Default),
        ];
        let outcome = client_elab
            .elab_modules_on_demand(&all_specs, &[4], Some(&mut prov), false)
            .unwrap_or_else(|(i, e)| panic!("lazy umbrella client failed at {i}: {e}"));

        assert_eq!(
            outcome.elaborated_items, 1,
            "expected only client's 1 theorem to elaborate"
        );
        assert_eq!(
            outcome.replayed_items, 2,
            "expected only `TagA` and `get_a` to replay from the 12-item umbrella, got {}",
            outcome.replayed_items
        );
        // Confirm unused modules (`leaf_b`, `leaf_c`) and unused functions in `leaf_a`
        // were never committed into Ψ.
        let committed_keys: Vec<&str> = (0..client_elab.psi().bindings.len())
            .filter_map(|p| client_elab.global_key_at(p))
            .collect();
        assert!(committed_keys.contains(&"leaf_a::get_a"));
        assert!(committed_keys.contains(&"client::use_one"));
        assert!(!committed_keys.iter().any(|k| k.starts_with("leaf_b::")));
        assert!(!committed_keys.iter().any(|k| k.starts_with("leaf_c::")));
        assert!(!committed_keys.contains(&"leaf_a::unused_a1"));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn elab_items_on_demand_replays_deps_and_skips_forced_target() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-item-demand-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DeclRecordCache::new(&dir);

        let src = "\
fn helper(n: Nat) -> Nat { Succ(n) }
fn unrelated1() -> Nat { 10 }
fn unrelated2() -> Nat { 20 }
theorem target_thm(): helper(4) = 5 { refl }
theorem unrelated_thm(): unrelated1() = 10 { refl }
";
        let specs = [("demo", src, LintProfile::Default)];

        // 1. Cold demand-cone check of ONLY `target_thm` (item index 3):
        //    materializes `helper` + `target_thm`, never touching unrelated items.
        let mut elab1 = Elaborator::with_prelude().expect("prelude");
        let mut psi1 = PsiHashIndex::new();
        let out1 = elab1
            .elab_items_on_demand(&specs, &[(0, 3)], None, true)
            .unwrap_or_else(|(i, e)| panic!("cold item demand failed at {i}: {e}"));
        assert_eq!(out1.elaborated_items, 2);
        assert_eq!(out1.replayed_items, 0);
        cache
            .save_module_records(&out1, &[], &elab1, &mut psi1)
            .expect("save module records");

        // 2. Warm demand-cone check with `target_thm` skipped: `helper` replays
        //    from DeclRecordCache while `target_thm` elaborates fresh!
        let bundle = cache
            .load_module_records("demo", ImageFreshness::Exact)
            .expect("load demo records");
        let mut skip = BTreeMap::new();
        skip.insert("demo".to_string(), BTreeSet::from(["target_thm".to_string()]));
        let mut elab2 = Elaborator::with_prelude().expect("prelude");
        let mut psi2 = PsiHashIndex::new();
        let mut prov = IncrementalDeclProvider::from_bundles(vec![&bundle], &mut psi2)
            .with_skip_names(skip);
        let out2 = elab2
            .elab_items_on_demand(&specs, &[(0, 3)], Some(&mut prov), true)
            .unwrap_or_else(|(i, e)| panic!("warm item demand failed at {i}: {e}"));
        assert_eq!(out2.replayed_items, 1, "helper should replay");
        assert_eq!(out2.elaborated_items, 1, "target_thm should elaborate fresh");

        let committed_keys: Vec<&str> = (0..elab2.psi().bindings.len())
            .filter_map(|p| elab2.global_key_at(p))
            .collect();
        assert!(committed_keys.contains(&"demo::helper"));
        assert!(committed_keys.contains(&"demo::target_thm"));
        assert!(!committed_keys.contains(&"demo::unrelated1"));
        assert!(!committed_keys.contains(&"demo::unrelated_thm"));

        // Verify visibility-tagged and mutual-group slice matching.
        let skip_set = BTreeSet::from(["odd".to_string(), "secret".to_string()]);
        assert!(slice_matches_any_name("even\nodd\0fn even...", &skip_set));
        assert!(slice_matches_any_name("priv\0secret\0fn secret...", &skip_set));
        assert!(slice_matches_any_name("pkg\0even\nodd\0fn even...", &skip_set));
        assert!(!slice_matches_any_name("helper\0fn helper...", &skip_set));

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn clean_module_stamp_round_trips_and_rejects_corruption_and_stale() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-clean-stamp-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DeclRecordCache::new(&dir);

        let key = ModuleCacheKey::from_bytes([0x42u8; 32]);
        let iface = DeclRecordCache::clean_stamp_interface(key);
        assert_eq!(cache.peek_clean_module_interface(key, ImageFreshness::Exact), None);

        cache
            .save_clean_module_stamp(key, iface)
            .expect("save clean stamp");
        assert_eq!(
            cache.peek_clean_module_interface(key, ImageFreshness::Exact),
            Some(iface)
        );
        assert_eq!(
            cache.peek_clean_module_interface(key, ImageFreshness::AcceptStale),
            Some(iface)
        );

        // Wrong key misses cleanly.
        let other = ModuleCacheKey::from_bytes([0x99u8; 32]);
        assert_eq!(cache.peek_clean_module_interface(other, ImageFreshness::Exact), None);

        // Simulated stale build: different SemanticsIdentity with valid checksum
        // is rejected under Exact and accepted under AcceptStale.
        let path = cache.clean_stamp_path(key);
        let mut stale = std::fs::read(&path).unwrap();
        stale[40] ^= 0xFF;
        let new_sum = sha256(&stale[0..104]);
        stale[104..136].copy_from_slice(&new_sum);
        std::fs::write(&path, &stale).unwrap();
        assert_eq!(cache.peek_clean_module_interface(key, ImageFreshness::Exact), None);
        assert_eq!(
            cache.peek_clean_module_interface(key, ImageFreshness::AcceptStale),
            Some(iface)
        );

        // Bit-flip corruption fails checksum even under AcceptStale.
        stale[75] ^= 0x01;
        std::fs::write(&path, &stale).unwrap();
        assert_eq!(
            cache.peek_clean_module_interface(key, ImageFreshness::AcceptStale),
            None
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}
