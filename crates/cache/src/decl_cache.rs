//! Persistent content-addressed cache for relocatable `DeclRecord` bundles
//! (`docs/language/package-order-independence-design.md` §8, Stage 2).
//!
//! Stores cyclic SCC bundles (and individual relocatable `DeclRecord`s) under
//! `<cache_dir>/decl-records/`:
//! - Exact SCC key (`<exact_hex>.hscc`): byte-identical SCC + upstream world,
//!   replayed directly via [`replay_exact_scc`] with zero parsing/elaboration
//!   and full verdict-store vouching. A sparse edit can reference one
//!   checksummed full exact snapshot plus inline replacement records.
//! - Latest SCC bundle (`latest-<scc_id_hex>.hscc`): loaded on an exact miss
//!   (e.g. one theorem or function edited inside a cyclic SCC) to power
//!   [`IncrementalDeclProvider`], replaying every unchanged item whose
//!   Merkle dependency hashes and static name/registry fingerprint still match.
//! - Per-module store (`mod-<hash>.hscc`): a directory and independent payloads
//!   for [`DemandDeclProvider`], which decodes only requested source slices.
//! - Proof edit hint (`mod-<hash>.proof`): one bounded source version and
//!   checksum of a full exact base for ordered single-proof replay.

mod edit_runs;
mod exact_edit;
mod identity;
#[cfg(test)]
mod generator_tests;
mod module_records;
mod retained;
pub use retained::RetainedCheck;
use module_records::ModuleRecords;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use heather_elab::stats::{self, Counter, Timer};
use heather_elab::{
    CyclicElabOutcome, DeclRecord, DeclReplayProvider, Elaborator, Lint, LintProfile,
    ModuleImageLimits, ModuleReplayError, Scope, Warning, decode_decl_records, decode_scopes,
    encode_decl_records, encode_scopes, image_format,
};

use crate::merkle::{DigestMemo, Hash, PrefixSlot, materialize_opaque_slots, materialize_slots};
use crate::module_image::{
    ImageFreshness, ModuleCacheKey, SemanticsIdentity, decode_warnings, encode_warnings,
};
use crate::sha256::{Sha256, hex, sha256};

const MAGIC: &[u8; 8] = b"HTHSCC\0\x03";
const WITH_IMPORT_WARNINGS: &[u8; 8] = b"HTHSCC\0\x04";
const WITH_ENVIRONMENT: &[u8; 8] = b"HTHSCC\0\x06";
const WITH_PROOF_INDEX: &[u8; 8] = b"HTHSCC\0\x05";
const MAX_PROOF_INDEX: usize = 16 << 20;
const CLEAN_STAMP_MAGIC: &[u8; 8] = b"HTHCLN\0\x02";
const CLEAN_STAMP_LEN: usize = 8 + 32 + 32 + 32 + 32;
const DOMAIN_EXACT_KEY: &[u8] = b"heather/scc-exact-key/1\0";
const DOMAIN_SCC_ID: &[u8] = b"heather/scc-id/1\0";
const DOMAIN_WORLD_DIGEST: &[u8] = b"heather/scc-world-digest/3\0";
const DOMAIN_MODULE_RECORDS: &[u8] = b"heather/decl-module-records/1\0";
const DOMAIN_CLEAN_STAMP_INTERFACE: &[u8] = b"heather/decl-clean-stamp-interface/1\0";
const MAX_CACHED_MODULE_RECORDS: usize = 4096;
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

/// One upstream Ψ position referenced by a [`DeclRecord`], paired with its
/// canonical global key (when named), its Merkle binding hash, and whether
/// the declaration observed its body (`observe_body = true` uses full Merkle
/// hashes; `observe_body = false` uses withheld-interface-opaque Merkle hashes
/// so edits to another module's `interface fn` body keep the hash unchanged).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct DepSlot {
    pub old_abs: usize,
    pub global_key: Option<String>,
    /// Only for anonymous slots in the per-module store. This can order
    /// cache probes but never participates in binding identity.
    pub owner_hint: Option<String>,
    pub hash: Hash,
    pub observe_body: bool,
}

// Upgrade a stored payload when we learned a new scheduling hint. Exact
// snapshots and captures without the producer need no such upgrade.
fn reusable_dependencies(stored: &[DepSlot], incoming: &[DepSlot]) -> bool {
    stored.len() == incoming.len() && stored.iter().zip(incoming).all(|(old, new)| {
        old.global_key == new.global_key && old.hash == new.hash && old.observe_body == new.observe_body
            && (new.owner_hint.is_none() || new.owner_hint == old.owner_hint)
    })
}

/// Incremental Merkle binding hash index over an [`Elaborator`]'s live Ψ,
/// tracking both full hashes (including `interface fn` bodies) and
/// interface-opaque hashes (counting `interface fn` bindings by type alone,
/// `issues/interface-body-early-cutoff.md`).
#[derive(Default)]
pub struct PsiHashIndex {
    // The inverse maps cover 0..indexed. Beyond it, either Merkle walk
    // and either replay identity may be demanded independently.
    lazy: bool,
    indexed: usize,
    slots: Vec<PrefixSlot>,
    memo: DigestMemo,
    // Keep the kernel Merkle slots untouched: materializing a prefix in
    // multiple syncs must produce the same hashes as doing it all at once.
    // Only the replay identities include the surface call signature.
    replay_hashes: Vec<ReplayIdentity>,
    // Scratch for world_digest. Like the pointer memos this is rebuilt
    // after a snapshot, and reset with the index on rollback.
    encoded_bindings: Vec<u8>,
    encoded_len: usize,
    by_hash: BTreeMap<Hash, usize>,
    by_key_and_hash: BTreeMap<(String, Hash), usize>,
    opaque_slots: Vec<PrefixSlot>,
    opaque_memo: DigestMemo,
    by_opaque_hash: BTreeMap<Hash, usize>,
    by_key_and_opaque_hash: BTreeMap<(String, Hash), usize>,
}

#[derive(Clone, Default, PartialEq, Eq)]
struct ReplayIdentity {
    full: Option<Hash>,
    opaque: Option<Hash>,
    anonymous: bool,
}

impl ReplayIdentity {
    fn observed(&self, body: bool) -> Option<Hash> {
        if body { self.full } else { self.opaque }
    }
}

impl PsiHashIndex {
    pub fn new() -> Self {
        Self::default()
    }

    /// For ordered native replay. Build the inverse maps only on a
    /// displacement or an explicit sync (such as a world digest).
    pub fn new_lazy() -> Self {
        Self { lazy: true, ..Self::default() }
    }

    // The binding identities are immutable at the checkpoint. Pointer
    // memos are scratch space private to the current traversal.
    /// Retain with the corresponding checked semantic image only. Resume
    /// over a fork of that same image, never an unrelated Ψ of equal size.
    pub fn snapshot(&self) -> Self {
        Self {
            lazy: self.lazy,
            indexed: self.indexed,
            slots: self.slots.clone(),
            replay_hashes: self.replay_hashes.clone(),
            by_hash: self.by_hash.clone(),
            by_key_and_hash: self.by_key_and_hash.clone(),
            opaque_slots: self.opaque_slots.clone(),
            by_opaque_hash: self.by_opaque_hash.clone(),
            by_key_and_opaque_hash: self.by_key_and_opaque_hash.clone(),
            ..Self::default()
        }
    }

    fn grow(&mut self, elab: &Elaborator) {
        let len = elab.psi().bindings.len();
        if self.slots.len() > len {
            // Discard all tentative hashes after rollback.
            *self = Self { lazy: self.lazy, ..Self::default() };
        }
        let start = self.slots.len();
        if start == len { return; }
        self.slots.resize(len, PrefixSlot::Uncomputed);
        self.replay_hashes.resize_with(len, ReplayIdentity::default);
        // Both walks agree before the first withheld interface.
        if self.opaque_slots.is_empty() {
            let Some(split) = (start..len).find(|&at| elab.interface_module_at(at).is_some()) else {
                return;
            };
            self.opaque_slots.extend_from_slice(&self.slots[..split]);
        }
        self.opaque_slots.resize(len, PrefixSlot::Uncomputed);
    }

    fn call_hash(elab: &Elaborator, key: &str) -> impl Fn(Hash) -> Hash {
        let mut prefix = Sha256::new();
        prefix.update(b"heather/decl-call/1\0");
        prefix.update(&elab.decl_call_signature(key));
        move |hash| {
            let mut h = prefix.clone();
            h.update(&hash);
            h.finish()
        }
    }

    // The caller has already grown the sparse vectors to the live Ψ.
    fn demand_hash(&mut self, elab: &Elaborator, pos: usize, observe_body: bool) -> Option<Hash> {
        let id = self.replay_hashes.get_mut(pos)?;
        let opaque = !observe_body && !self.opaque_slots.is_empty();
        let cached = if opaque { id.opaque } else { id.full };
        if let Some(hash) = cached { return Some(hash); }
        let raw = if opaque {
            if self.opaque_slots[pos] == PrefixSlot::Uncomputed {
                materialize_opaque_slots(elab.psi(), &mut self.opaque_slots, vec![pos], &mut self.opaque_memo,
                    &|at| elab.is_assumption_at(at), &|at| elab.interface_module_at(at).is_some());
            }
            self.opaque_slots[pos].to_option()
        } else {
            if self.slots[pos] == PrefixSlot::Uncomputed {
                materialize_slots(elab.psi(), &mut self.slots, vec![pos], &mut self.memo,
                    &|at| elab.is_assumption_at(at));
            }
            self.slots[pos].to_option()
        };
        let raw = raw?;
        let key = elab.global_key_at(pos);
        let hash = match key {
            Some(key) => Self::call_hash(elab, key)(raw),
            None => raw,
        };
        id.anonymous = key.is_none();
        if opaque { id.opaque = Some(hash); } else { id.full = Some(hash); }
        if self.opaque_slots.is_empty() { id.opaque = Some(hash); }
        Some(hash)
    }

    fn matches_at(&mut self, elab: &Elaborator, slot: &DepSlot, pos: usize) -> bool {
        self.grow(elab);
        pos < self.slots.len() && elab.global_key_at(pos) == slot.global_key.as_deref()
            && self.demand_hash(elab, pos, slot.observe_body) == Some(slot.hash)
    }

    fn capture(&mut self, elab: &Elaborator, records: &[DeclRecord]) -> Option<Vec<Vec<DepSlot>>> {
        if !self.lazy {
            self.sync(elab);
            return compute_dep_slots(records, elab, self);
        }
        self.grow(elab);
        records.iter().map(|rec| {
            collect_dep_slots(rec, elab, |pos, body| self.demand_hash(elab, pos, body))
        }).collect()
    }

    fn resolve(&mut self, elab: &Elaborator, slot: &DepSlot, preferred: usize) -> Option<usize> {
        if self.lazy && self.matches_at(elab, slot, preferred) {
            return Some(preferred);
        }
        self.sync(elab);
        self.find_at(slot, preferred)
    }

    /// Complete any sparse walks and index the entire prefix for relocation.
    pub fn sync(&mut self, elab: &Elaborator) {
        self.grow(elab);
        let start = self.indexed;
        let len = self.slots.len();
        if start == len { return; }
        materialize_slots(
            elab.psi(),
            &mut self.slots,
            (start..len).collect(),
            &mut self.memo,
            &|at| elab.is_assumption_at(at),
        );
        if !self.opaque_slots.is_empty() {
            materialize_opaque_slots(
                elab.psi(),
                &mut self.opaque_slots,
                (start..len).collect(),
                &mut self.opaque_memo,
                &|at| elab.is_assumption_at(at),
                &|at| elab.interface_module_at(at).is_some(),
            );
        }
        for pos in start..len {
            let key = elab.global_key_at(pos);
            let mut full = self.slots[pos].to_option();
            let mut opaque = if self.opaque_slots.is_empty() { full } else { self.opaque_slots[pos].to_option() };
            if let Some(k) = key {
                let with_signature = Self::call_hash(elab, k);
                let same = full == opaque;
                full = full.map(&with_signature);
                opaque = if same { full } else { opaque.map(with_signature) };
                if let Some(h) = full {
                    self.by_key_and_hash.entry((k.to_string(), h)).or_insert(pos);
                }
                if let Some(h) = opaque {
                    self.by_key_and_opaque_hash.entry((k.to_string(), h)).or_insert(pos);
                }
            } else {
                if let Some(h) = full {
                    self.by_hash.entry(h).or_insert(pos);
                }
                if let Some(h) = opaque {
                    self.by_opaque_hash.entry(h).or_insert(pos);
                }
            }
            self.replay_hashes[pos] = ReplayIdentity { full, opaque, anonymous: key.is_none() };
        }
        self.indexed = len;
    }

    /// Full replay identity of Ψ binding at `pos`, if materialized and non-poisoned.
    pub fn hash_at(&self, pos: usize) -> Option<Hash> {
        self.replay_hashes.get(pos)?.full
    }

    /// Replay identity counting an `interface fn` by signature alone.
    pub fn opaque_hash_at(&self, pos: usize) -> Option<Hash> {
        self.replay_hashes.get(pos)?.opaque
    }

    /// A named dependency must still resolve to that same global. A sibling
    /// with the old body can otherwise stand in for an edited (or still
    /// undemanded) function, silently changing the theorem being checked.
    pub fn find_counterpart(&self, slot: &DepSlot) -> Option<usize> {
        self.find_at(slot, slot.old_abs)
    }

    fn find_at(&self, slot: &DepSlot, preferred: usize) -> Option<usize> {
        let (named, anonymous) = if slot.observe_body {
            (&self.by_key_and_hash, &self.by_hash)
        } else {
            (&self.by_key_and_opaque_hash, &self.by_opaque_hash)
        };
        match &slot.global_key {
            Some(key) => named.get(&(key.clone(), slot.hash)),
            None => {
                // Identical anonymous bindings can occur several times.
                // Collapsing their positions changes references inside an
                // opened proof, even during an exact replay. Prefer the
                // producer's position only when it is still a valid match.
                if let Some(id) = self.replay_hashes.get(preferred)
                    && id.anonymous
                    && id.observed(slot.observe_body) == Some(slot.hash)
                {
                    return Some(preferred);
                }
                anonymous.get(&slot.hash)
            }
        }.copied()
    }

    /// Deterministic digest of all binding hashes currently in `elab.psi()`
    /// (used to key an SCC's upstream dependency world).
    pub fn world_digest(&mut self, elab: &Elaborator) -> Hash {
        self.sync(elab);
        let mut h = Sha256::new();
        h.update(DOMAIN_WORLD_DIGEST);
        for interface in elab.decl_scope_interfaces() {
            h.update(&(interface.len() as u64).to_le_bytes());
            h.update(&interface);
        }
        h.update(&0u64.to_le_bytes());
        h.update(&(self.slots.len() as u64).to_le_bytes());
        // The scope interfaces and binding count precede this stream, so
        // the SHA state itself cannot be reused. Append just the new slots
        // at SCC boundaries, when their names have been committed. This
        // preserves the on-disk key without looking up every name again.
        let bytes = &mut self.encoded_bindings;
        for pos in self.encoded_len..self.replay_hashes.len() {
            if let Some(hash) = self.replay_hashes[pos].full {
                bytes.push(1);
                bytes.extend_from_slice(&hash);
            } else {
                bytes.push(0);
            }
            if let Some(key) = elab.global_key_at(pos) {
                bytes.push(1);
                bytes.extend_from_slice(&(key.len() as u32).to_le_bytes());
                bytes.extend_from_slice(key.as_bytes());
            } else {
                bytes.push(0);
            }
        }
        self.encoded_len = self.replay_hashes.len();
        h.update(bytes);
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
        Self::compute_hashed(
            modules.iter().map(|&(name, src, lint)| (name, sha256(src.as_bytes()), lint)),
            upstream_world_digest, review_lints, meaning_check,
        )
    }

    /// Same key when the loader already hashed the exact source bytes.
    pub fn compute_hashed<'a>(
        modules: impl ExactSizeIterator<Item = (&'a str, Hash, LintProfile)>,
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
        for (name, digest, profile) in modules {
            h.update(&(name.len() as u64).to_le_bytes());
            h.update(name.as_bytes());
            h.update(&digest);
            h.update(&[lint_profile_tag(profile)]);
        }
        Self(h.finish())
    }
}

// A clean upstream interface may survive a source edit. Static tables
// also contain private names, item ordinals and spans, so bind them to
// the complete ordered sources and lint profiles, including the original
// target. Only publication and cold reconstruction pay this cost.
fn proof_index_hash(modules: &[(&str, &str, LintProfile)], bytes: &[u8]) -> Hash {
    SccCacheKey::compute(modules, &sha256(bytes), false, false).0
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
    /// This group's contribution to the native replay key, covered by
    /// the same checksum as its declarations. Absent on legacy bundles.
    pub environment: Option<Hash>,
    // Unused-import diagnostics are emitted after all captured records.
    // Their spans belong to the whole file and must never move with an item.
    import_warnings: Vec<Vec<Warning>>,
    // Only full exact snapshots identify an optional static demand index.
    proof_index: Option<Hash>,
}

/// Persistent on-disk store for [`LoadedSccBundle`]s under `<cache_dir>/decl-records/`.
#[derive(Clone)]
pub struct DeclRecordCache {
    dir: PathBuf,
    /// Optional read-only shipped toolchain cache (`<prefix>/share/heather/cache/decl-records`).
    /// Consulted on reads when absent in `dir`; never written to.
    fallback_dir: Option<PathBuf>,
    limits: ModuleImageLimits,
}

impl DeclRecordCache {
    pub fn new(cache_dir: &Path) -> Self {
        let dir = cache_dir.join("decl-records");
        let fallback_dir = crate::readonly_dir()
            .map(|p| p.join("decl-records"))
            .filter(|fb| fb != &dir);
        Self {
            dir,
            fallback_dir,
            limits: ModuleImageLimits::default(),
        }
    }

    /// Explicitly attach (or clear) a read-only fallback cache root (the
    /// parent containing `decl-records/`).
    pub fn with_fallback(mut self, readonly_cache_dir: Option<PathBuf>) -> Self {
        self.fallback_dir = readonly_cache_dir
            .map(|p| p.join("decl-records"))
            .filter(|fb| fb != &self.dir);
        self
    }

    fn read_path(&self, file_name: &str) -> PathBuf {
        let primary = self.dir.join(file_name);
        if primary.exists() {
            crate::record_primary_hit();
            return primary;
        }
        if let Some(fb) = &self.fallback_dir {
            let secondary = fb.join(file_name);
            if secondary.exists() {
                crate::record_readonly_hit();
                return secondary;
            }
        }
        primary
    }

    fn read_exact_path(&self, key: SccCacheKey) -> PathBuf {
        self.read_path(&format!("{}.hscc", hex(&key.0)))
    }

    fn read_latest_path(&self, scc_id: SccId) -> PathBuf {
        self.read_path(&format!("latest-{}.hscc", hex(&scc_id.0)))
    }

    fn read_module_path(&self, module: &str) -> PathBuf {
        self.read_module_sidecar(module, "hscc")
    }

    fn read_module_sidecar(&self, module: &str, ext: &str) -> PathBuf {
        let mut h = Sha256::new();
        h.update(DOMAIN_MODULE_RECORDS);
        h.update(module.as_bytes());
        self.read_path(&format!("mod-{}.{ext}", hex(&h.finish())))
    }

    fn read_clean_stamp_path(&self, key: ModuleCacheKey) -> PathBuf {
        self.read_path(&format!("clean-{}.hsc", hex(&key.bytes())))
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
        let bytes = std::fs::read(self.read_clean_stamp_path(key)).ok()?;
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
        let mut file = match std::fs::File::open(self.read_module_path(module)) {
            Ok(f) => f,
            Err(_) => return false,
        };
        let mut head = [0u8; 8 + 32];
        if file.read_exact(&mut head).is_err() {
            return false;
        }
        if !module_records::is_module(&head[..8]) {
            return false;
        }
        if freshness == ImageFreshness::Exact
            && head[8..40] != SemanticsIdentity::current().bytes()
        {
            return false;
        }
        true
    }

    /// Whether an exact bundle for `key` exists in either the writable store
    /// or its read-only fallback layer.
    pub fn has_exact(&self, key: SccCacheKey) -> bool {
        self.read_exact_path(key).is_file()
    }

    /// Load an exact SCC bundle matching `key` and `freshness`.
    pub fn load_exact(
        &self,
        key: SccCacheKey,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        let bundle = self.load_file(&self.read_exact_path(key))?;
        if freshness == ImageFreshness::Exact && bundle.semantics != SemanticsIdentity::current() {
            return None;
        }
        Some(bundle)
    }

    /// Replay a native whole-group candidate. The outer option reports
    /// success, the inner one is absent on older snapshots. Keep the
    /// dictionary shared and leave incremental metadata unmaterialized.
    pub fn try_replay_exact(
        &self, key: SccCacheKey, freshness: ImageFreshness, elab: &mut Elaborator,
        psi_index: &mut PsiHashIndex,
    ) -> Option<Option<Hash>> {
        let load = stats::guard(Timer::DeclLoad);
        let bytes = read_bounded(&self.read_exact_path(key), self.limits.max_bytes)?;
        if bytes.starts_with(exact_edit::MAGIC) {
            // Sparse edit reconstruction needs all of its source metadata.
            let bundle = exact_edit::decode(self, &bytes)?;
            if freshness == ImageFreshness::Exact && bundle.semantics != SemanticsIdentity::current() {
                return None;
            }
            drop(load);
            replay_exact_scc(elab, &bundle, psi_index).ok()?;
            return Some(bundle.environment);
        }
        let (header, mut r) = decode_header(&bytes, self.limits)?;
        if freshness == ImageFreshness::Exact && header.semantics != SemanticsIdentity::current() {
            return None;
        }
        let records = heather_elab::ReplayRecords::decode(r.bytes()?, self.limits).ok()?;
        let len = records.positions().len();
        let rows = read_slot_rows(&mut r, self.limits, records.positions())?;
        // Native replay doesn't emit import diagnostics. Still decode each
        // list with the same bounds before publishing a single binding.
        if r.size()? != len { return None; }
        for _ in 0..len { read_warning_list(&mut r, self.limits)?; }
        if !r.0.is_empty() { return None; }
        count_bundle(len);
        drop(load);
        let map = replay_mapping(psi_index, records.base(), elab.psi().bindings.len(),
            |i, j| rows.get(i, j));
        records.replay(elab, &header.scopes, &header.reexport_aliases, map)
            .inspect_err(|_| psi_index.sync(elab)).ok()?;
        Some(header.environment)
    }

    /// Load the latest bundle saved for `scc_id` (for incremental per-declaration
    /// replay when one file in the SCC was edited).
    pub fn load_latest(
        &self,
        scc_id: SccId,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        let bundle = self.load_file(&self.read_latest_path(scc_id))?;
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
        self.save_with_candidate(exact_key, scc_id, outcome, elab, psi_index, None)
    }

    /// Optionally index the same complete snapshot under a guarded
    /// candidate key. Dynamic items need the ordinary declaration pass
    /// whenever the transitive source key misses.
    pub fn save_with_candidate(
        &self,
        exact_key: SccCacheKey,
        scc_id: SccId,
        outcome: &CyclicElabOutcome,
        elab: &Elaborator,
        psi_index: &mut PsiHashIndex,
        native: Option<(Hash, Option<SccCacheKey>)>,
    ) -> std::io::Result<()> {
        let _store = stats::guard(Timer::DeclStore);
        let Some(dep_slots) = psi_index.capture(elab, &outcome.records) else {
            // Unhashable/poisoned dep: skip persisting this bundle cleanly.
            return Ok(());
        };

        let bytes = match encode_bundle(
            SemanticsIdentity::current(),
            &outcome.scopes,
            &outcome.reexport_aliases,
            &outcome.warnings,
            &outcome.records,
            &dep_slots,
            native.map(|(hash, _)| BundleIndex::Environment(hash)), self.limits,
        ) {
            Some(b) => b,
            None => return Ok(()),
        };

        std::fs::create_dir_all(&self.dir)?;
        let mut paths = vec![self.exact_path(exact_key), self.latest_path(scc_id)];
        if !outcome.has_dynamic_items && let Some((_, Some(key))) = native {
            paths.push(self.exact_path(key));
        }
        publish_bundle(&paths, &bytes)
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
        let _store = stats::guard(Timer::DeclStore);
        psi_index.sync(elab);
        let Some(slots) = compute_dep_slots(&outcome.records, elab, psi_index) else {
            return Ok(());
        };
        self.publish_exact(exact_key, outcome, &slots, None, None).map(|_| ())
    }

    /// Only a successfully published full bundle can anchor later edits.
    fn publish_exact(
        &self,
        key: SccCacheKey,
        outcome: &CyclicElabOutcome,
        dep_slots: &[Vec<DepSlot>],
        prior: Option<(&str, &ModuleRecords)>,
        proof_index: Option<Hash>,
    ) -> std::io::Result<Option<exact_edit::Base>> {
        std::fs::create_dir_all(&self.dir)?;
        let path = self.exact_path(key);
        if let Some((target, store)) = prior
            && let Some(bytes) = exact_edit::encode(self, key, target, store, outcome, dep_slots)
        {
            write_atomic(&path, &bytes)?;
            return Ok(None);
        }
        let Some(bytes) = encode_bundle(
            SemanticsIdentity::current(),
            &outcome.scopes,
            &outcome.reexport_aliases,
            &outcome.warnings,
            &outcome.records,
            dep_slots,
            proof_index.map(BundleIndex::Proof), self.limits,
        ) else {
            return Ok(None);
        };
        write_atomic(&path, &bytes)?;
        let checksum = bytes[bytes.len() - 32..].try_into().unwrap();
        Ok(Some(exact_edit::Base { key, checksum }))
    }

    /// Load previously cached per-declaration records for a single `module`
    /// (for lazy umbrella replay via [`IncrementalDeclProvider::from_bundles`]).
    pub fn load_module_records(
        &self,
        module: &str,
        freshness: ImageFreshness,
    ) -> Option<LoadedSccBundle> {
        ModuleRecords::open(&self.read_module_path(module), freshness, self.limits)?.into_bundle(module)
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
        self.publish_records(outcome, replace_modules, elab, psi_index, &BTreeMap::new(), None)
            .map(|_| ())
    }

    fn publish_records(
        &self,
        outcome: &CyclicElabOutcome,
        replace_modules: &[&str],
        elab: &Elaborator,
        psi_index: &mut PsiHashIndex,
        loaded: &BTreeMap<String, Option<ModuleRecords>>,
        exact: Option<(SccCacheKey, Option<Hash>)>,
    ) -> std::io::Result<Option<exact_edit::Base>> {
        let _store = stats::guard(Timer::DeclStore);
        psi_index.sync(elab);

        // Both stores describe the same live bindings. Borrow the slots for
        // exact encoding, then move them into the per-module groups. A missing
        // hash rules out a bundle but still permits individual valid records.
        let mut prepared = Vec::new();
        let mut full = None;
        if let Some((key, proof_index)) = exact
            && let Some(slots) = compute_dep_slots(&outcome.records, elab, psi_index)
        {
            let prior = match replace_modules {
                [target] => loaded.get(*target).and_then(Option::as_ref).map(|store| (*target, store)),
                _ => None,
            };
            full = self.publish_exact(key, outcome, &slots, prior, proof_index).ok().flatten();
            prepared = slots;
        }
        let mut prepared = prepared.into_iter();
        let cur_sem = SemanticsIdentity::current();
        // Positions are meaningful only within this capture. An inductive
        // (for example) can contribute several anonymous kernel bindings.
        // Keep their scheduling metadata out of the exact snapshot above.
        let mut owners = BTreeMap::new();
        for rec in &outcome.records {
            if rec.item_name.contains(' ') {
                continue; // diagnostic labels for directives, instances, etc.
            }
            for pos in rec.base_psi_len..rec.base_psi_len.saturating_add(rec.extension.len()) {
                if elab.global_key_at(pos).is_none() {
                    owners.insert(pos, rec);
                }
            }
        }
        let mut by_mod: BTreeMap<&str, Vec<(&DeclRecord, Vec<DepSlot>)>> = BTreeMap::new();
        for rec in &outcome.records {
            let Some(mut slots) = prepared.next().or_else(|| compute_dep_slots_one(rec, elab, psi_index)) else {
                continue;
            };
            for slot in &mut slots {
                if slot.global_key.is_none() && let Some(owner) = owners.get(&slot.old_abs) {
                    slot.owner_hint = Some(format!("{}::{}", owner.module, owner.item_name));
                }
            }
            // An unchanged upstream record is already on disk. If anything
            // changed, read the latest file below before merging so we keep
            // other clients' additions since the first lookup.
            if !replace_modules.contains(&rec.module.as_str())
                && let Some(Some(prev)) = loaded.get(&rec.module)
                && prev.semantics == cur_sem
                && prev.records.get(&rec.source).is_some_and(|(old, deps, _)| {
                    // A sparse replay can omit earlier bindings. Absolute
                    // positions belong to the original record and relocate
                    // at lookup, so a position change alone needs no write.
                    old.static_fingerprint == rec.static_fingerprint
                        && (!rec.export_proofs_captured || old.export_proofs_captured)
                        && reusable_dependencies(deps, &slots)
                })
            {
                continue;
            }
            by_mod
                .entry(rec.module.as_str())
                .or_default()
                .push((rec, slots));
        }
        if by_mod.is_empty() {
            return Ok(None);
        }
        std::fs::create_dir_all(&self.dir)?;
        for (mod_name, incoming) in by_mod {
            let path = self.module_path(mod_name);
            let replace = replace_modules.contains(&mod_name);
            let patch = path.with_extension("patch.hscc");
            // A future edit will decode the whole base. Keep a large
            // upstream closure out of the read path for a small target.
            let base = full.filter(|_| replace && replace_modules.len() == 1
                && incoming.len() >= exact_edit::MIN_RECORDS
                && outcome.records.len() - incoming.len() <= incoming.len() / 4);
            if replace && base.is_none() && let Some(Some(store)) = loaded.get(mod_name)
                && let Some(bytes) = store.encode_patch(&incoming)
            {
                write_atomic(&patch, &bytes)?;
                continue;
            }
            let previous = if replace {
                None
            } else {
                ModuleRecords::open(&self.read_module_path(mod_name), ImageFreshness::Exact, self.limits)
            };
            if let Some(bytes) = module_records::encode(incoming, previous, replace, base, self.limits) {
                write_atomic(&path, &bytes)?;
                // A racing publication can at worst lose a cache hit. A patch
                // referring to another directory is never applied.
                let _ = std::fs::remove_file(patch);
            }
        }
        Ok(full)
    }

    fn load_file(&self, path: &Path) -> Option<LoadedSccBundle> {
        let _load = stats::guard(Timer::DeclLoad);
        let bytes = read_bounded(path, self.limits.max_bytes)?;
        if bytes.starts_with(exact_edit::MAGIC) {
            exact_edit::decode(self, &bytes)
        } else {
            decode_bundle(&bytes, self.limits)
        }
    }
}

fn read_bounded(path: &Path, limit: usize) -> Option<Vec<u8>> {
    use std::io::Read;
    let mut file = std::fs::File::open(path).ok()?;
    let len = usize::try_from(file.metadata().ok()?.len()).ok()?;
    if len > limit {
        return None;
    }
    let mut bytes = vec![0; len];
    file.read_exact(&mut bytes).ok()?;
    Some(bytes)
}

/// Replay a full cached [`LoadedSccBundle`] onto `elab` on an exact SCC hit,
/// with zero source parsing or elaboration and full verdict-store vouching.
pub fn replay_exact_scc(
    elab: &mut Elaborator,
    bundle: &LoadedSccBundle,
    psi_index: &mut PsiHashIndex,
) -> Result<Vec<Vec<Warning>>, ModuleReplayError> {
    let old_base = bundle.records.first().map_or(0, |r| r.base_psi_len);
    let new_base = elab.psi().bindings.len();
    let map = replay_mapping(psi_index, old_base, new_base,
        |i, j| bundle.dep_slots.get(i)?.get(j));
    let replay = elab.replay_scc_records(
        &bundle.scopes, &bundle.records, &bundle.reexport_aliases, map,
    );
    let mut warnings = replay.inspect_err(|_| {
        // replay_scc_records rolls back the elaborator on failure. Discard
        // hashes of tentative records before fresh elaboration can refill
        // those positions.
        psi_index.sync(elab);
    })?;
    for (module, imports) in warnings.iter_mut().zip(&bundle.import_warnings) {
        module.extend_from_slice(imports);
    }
    Ok(warnings)
}

fn replay_mapping<'a>(
    psi_index: &'a mut PsiHashIndex, old_base: usize, new_base: usize,
    slot_at: impl Fn(usize, usize) -> Option<&'a DepSlot> + 'a,
) -> impl FnMut(usize, usize, &Elaborator) -> Option<usize> + 'a {
    let mut record = None;
    let mut next = 0;
    let mut anchor = (0, 0);
    move |rec_idx, old_abs, live_elab| {
        let _validate = stats::guard(Timer::DeclValidate);
        // The decoder checks that slots follow dep_positions exactly.
        if record != Some(rec_idx) {
            record = Some(rec_idx);
            next = 0;
            anchor = (0, 0);
        }
        let slot = slot_at(rec_idx, next)?;
        next += 1;
        if slot.old_abs != old_abs {
            return None;
        }
        if slot.global_key.is_some() {
            let pos = psi_index.resolve(live_elab, slot, old_abs)?;
            anchor = (old_abs, pos);
            return Some(pos);
        }
        // Identical anonymous bindings can occur repeatedly in an
        // opened proof. An unrelated support edit may have shifted
        // both this SCC and its imports. Try the preceding named
        // dependency's displacement, then the SCC's. These are only
        // hints: find_at still verifies anonymity and the full identity.
        let shifted = old_abs.checked_add(new_base)?.checked_sub(old_base);
        if old_abs < old_base {
            let preferred = old_abs.checked_sub(anchor.0)?.checked_add(anchor.1)?;
            let found = psi_index.resolve(live_elab, slot, preferred)?;
            if found == preferred {
                return Some(found);
            }
        }
        psi_index.resolve(live_elab, slot, shifted.unwrap_or(old_abs))
    }
}

/// Incremental and lazy-umbrella per-declaration [`DeclReplayProvider`] backed
/// by one or more [`LoadedSccBundle`]s and a live [`PsiHashIndex`].
pub struct IncrementalDeclProvider<'a> {
    /// `(module, source_slice)` -> `(bundle_idx, record_idx)`.
    index: BTreeMap<(&'a str, &'a str), (usize, usize)>,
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
                index.insert((rec.module.as_str(), rec.source.as_str()), (b_idx, r_idx));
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
    fn tracks_generators(&self) -> bool {
        self.bundles.len() == 1 && self.skip_names.is_empty()
    }

    fn lookup(
        &mut self,
        elab: &Elaborator,
        module: &str,
        source_slice: &str,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        stats::count(Counter::DeclLookups);
        let _validate = stats::guard(Timer::DeclValidate);
        if let Some(names) = self.skip_names.get(module)
            && slice_matches_any_name(source_slice, names)
        {
            return None;
        }
        let &(b_idx, rec_idx) = self.index.get(&(module, source_slice))?;
        let bundle = self.bundles[b_idx];
        let rec = &bundle.records[rec_idx];
        let dep_map = validate_record(elab, self.psi_index, rec, &bundle.dep_slots[rec_idx], None)?;
        Some((rec, dep_map))
    }
}

/// One process-local proof checkpoint. The daemon lends it to at most
/// one request at a time. The provider revalidates the hint, base identity
/// and source edit against the current upstream closure on every loan.
#[derive(Default)]
pub struct ResidentProof {
    prime: Option<retained::Prime>,
    retained: Option<retained::Retained>,
    edit: Option<ProofEdit>,
    prefix: Option<heather_elab::decl_record::ProofPrefix>,
    bindings: PsiHashIndex,
    moved: BTreeMap<usize, usize>,
}

impl ResidentProof {
    pub fn local_error_declaration(&self, target: usize, src: &str, pos: usize) -> Option<String> {
        self.checkpoint()?.local_error_declaration(target, src, pos)
    }

    pub fn local_body_edit(&self, target: usize, src: &str) -> bool {
        self.checkpoint().is_some_and(|p| p.is_local_body_edit(target, src))
    }

    fn checkpoint(&self) -> Option<&heather_elab::decl_record::ProofPrefix> {
        if let Some(prime) = &self.prime { return Some(&prime.prefix); }
        self.retained.as_ref()?;
        self.prefix.as_ref()
    }
}

#[derive(Clone)]
struct ProofEdit {
    base: exact_edit::Base,
    stamp: Option<(std::time::SystemTime, u64)>,
    bundle: Arc<LoadedSccBundle>,
    changed: usize,
    shift: isize,
    // Positions of successfully replayed producers displaced by new demands.
    moved: BTreeMap<usize, usize>,
}

/// Demand checks can see the whole import graph but usually touch few
/// modules. Open a module's store on its first lookup and remember misses
/// for the duration of this check only.
pub struct DemandDeclProvider<'a> {
    cache: &'a DeclRecordCache,
    proof_edit: Option<ProofEdit>,
    resident: Option<&'a mut ResidentProof>,
    pending: Option<heather_elab::decl_record::ProofPrefix>,
    original: Option<String>,
    index_image: Option<Vec<u8>>,
    prime_proofs: bool,
    proof_inputs: Option<(&'a [(&'a str, &'a str, LintProfile)], usize)>,
    freshness: ImageFreshness,
    psi_index: PsiHashIndex,
    loaded: BTreeMap<String, Option<ModuleRecords>>,
    skip_modules: &'a [&'a str],
    skip_names: Option<&'a BTreeMap<String, BTreeSet<String>>>,
}

impl<'a> DemandDeclProvider<'a> {
    pub fn new(
        cache: &'a DeclRecordCache,
        freshness: ImageFreshness,
        skip_modules: &'a [&'a str],
        skip_names: Option<&'a BTreeMap<String, BTreeSet<String>>>,
    ) -> Self {
        Self {
            cache,
            proof_edit: None,
            resident: None,
            pending: None,
            original: None,
            index_image: None,
            prime_proofs: false,
            proof_inputs: None,
            freshness,
            psi_index: PsiHashIndex::new(),
            loaded: BTreeMap::new(),
            skip_modules,
            skip_names,
        }
    }

    pub fn retain_prefix(&mut self, slot: &'a mut ResidentProof, prime_proofs: bool) {
        self.prime_proofs = prime_proofs;
        self.resident = Some(slot);
    }

    /// Keep one bounded source hint per target. It has no authority: the
    /// caller parses both versions and derives the old exact key over the
    /// *current* upstream world. Only a full exact snapshot can be a base.
    pub fn prepare_proof_edit(
        &mut self,
        modules: &'a [(&'a str, &'a str, LintProfile)],
        target: usize,
        identify: impl FnOnce(&str, SccCacheKey, Option<usize>) -> Option<(usize, isize)>,
    ) -> Option<()> {
        let &(module, src, _) = modules.get(target)?;
        const LIMIT: usize = 4 << 20;
        if src.len() > LIMIT || self.freshness != ImageFreshness::Exact
            || !self.skip_modules.is_empty() || self.skip_names.is_some()
        {
            return None;
        }
        self.proof_inputs = Some((modules, target));
        let _load = stats::guard(Timer::DeclLoad);
        let path = self.cache.read_module_sidecar(module, "proof");
        let hint = read_bounded(&path, LIMIT + 64)?;
        let mut reader = Reader(&hint);
        let base = exact_edit::Base::read(&mut reader)?;
        // A retained prefix proves the difference against this same
        // base transitively. The caller still authenticates the old key.
        let local = self.resident.as_ref().and_then(|r| {
            let edit = r.edit.as_ref()?;
            if edit.base.key != base.key || edit.base.checksum != base.checksum { return None; }
            r.checkpoint()?.local_start(target, src)
        });
        let original = std::str::from_utf8(reader.0).ok()?;
        let (start, shift) = identify(original, base.key, local)?;
        let path = self.cache.read_exact_path(base.key);
        let stamp = self.resident.as_ref().and_then(|_| {
            let m = path.metadata().ok()?;
            Some((m.modified().ok()?, m.len()))
        });
        if let Some(saved) = self.resident.as_ref().and_then(|r| r.edit.as_ref())
            && saved.base.key == base.key && saved.base.checksum == base.checksum
            && stamp.is_some() && stamp == saved.stamp
            && (saved.bundle.records[saved.changed].span_start == start
                || self.resident.as_ref()?.prime.is_some())
        {
            let changed = if saved.bundle.records[saved.changed].span_start == start {
                saved.changed
            } else {
                saved.bundle.records.iter().position(|r| r.module == module && r.span_start == start)?
            };
            self.proof_edit = Some(ProofEdit { changed, shift, ..saved.clone() });
            return Some(());
        }
        if let Some(r) = self.resident.as_deref_mut() {
            *r = ResidentProof::default();
        }
        let bundle = self.cache.read_original(base)?;
        let changed = bundle.records.iter().position(|r| r.module == module && r.span_start == start)?;
        let edit = ProofEdit { base, stamp, bundle, changed, shift, moved: BTreeMap::new() };
        if let Some(r) = self.resident.as_deref_mut() {
            r.edit = Some(edit.clone());
            self.original = self.prime_proofs.then(|| original.to_owned());
        }
        self.proof_edit = Some(edit);
        Some(())
    }

    /// Reuse the decoded files for a second pass over the same sources.
    /// Binding positions and hashes belong to the previous elaborator.
    pub fn for_new_elaborator(self) -> Self {
        Self { psi_index: PsiHashIndex::new(), ..self }
    }

    fn proof_target(&self, records: &[DeclRecord]) -> Option<(&'a str, &'a str)> {
        let (modules, target) = self.proof_inputs?;
        let (module, src, _) = modules[target];
        let n = records.iter().filter(|r| r.module == module).count();
        // Tiny clients stay lazy. Target-dominated snapshots already
        // have a compact base in their per-module directory.
        (n >= exact_edit::MIN_RECORDS && records.len() - n > n / 4).then_some((module, src))
    }

    /// Publish the two independent stores best-effort after a successful check.
    pub fn publish(
        mut self,
        outcome: &CyclicElabOutcome,
        elab: &Elaborator,
        replace_modules: &[&str],
        exact: Option<SccCacheKey>,
    ) {
        // A compact edit already refers to the original full snapshot.
        // Leave its independent module stores in place for other clients.
        if let (Some(edit), Some(key)) = (&self.proof_edit, exact) {
            let _store = stats::guard(Timer::DeclStore);
            self.psi_index.sync(elab);
            if let Some(slots) = compute_dep_slots(&outcome.records, elab, &self.psi_index)
                && let Some(bytes) = exact_edit::encode_proof(self.cache, key, edit, outcome, &slots, &self.psi_index)
                && write_atomic(&self.cache.exact_path(key), &bytes).is_ok()
            {
                if let Some(r) = self.resident.as_deref_mut() {
                    r.retained = retained::Retained::capture(edit, outcome, &slots, &self.psi_index);
                }
                return;
            }
        }
        let image = self.index_image.as_deref().and_then(|bytes| {
            let _store = stats::guard(Timer::DeclStore);
            self.psi_index.sync(elab);
            identity::encode(bytes, &outcome.records, elab, &self.psi_index)
        });
        let publication = exact.map(|key| {
            let hash = image.as_deref().zip(self.proof_inputs).map(|(bytes, (modules, _))|
                proof_index_hash(modules, bytes));
            (key, hash)
        });
        let Ok(Some(base)) = self.cache.publish_records(
            outcome, replace_modules, elab, &mut self.psi_index, &self.loaded, publication,
        ) else { return };
        if let Some((module, src)) = self.proof_target(&outcome.records) {
            let path = self.cache.module_path(module).with_extension("proof");
            if let Some(mut bytes) = image {
                bytes.extend_from_slice(&base.checksum);
                let _ = write_atomic(&path.with_extension("demand"), &bytes);
            }
            let mut bytes = Vec::with_capacity(src.len() + 64);
            base.write(&mut bytes);
            bytes.extend_from_slice(src.as_bytes());
            if write_atomic(&path, &bytes).is_ok()
                && let Some(prefix) = self.pending
                && let Some(saved) = self.resident
            {
                saved.install_prime(self.cache, base, module, src, prefix, outcome, elab, self.psi_index);
            }
        }
    }
}

impl DeclReplayProvider for DemandDeclProvider<'_> {
    fn proof_edit(&self) -> Option<(&[DeclRecord], usize, isize)> {
        let edit = self.proof_edit.as_ref()?;
        Some((&edit.bundle.records, edit.changed, edit.shift))
    }

    fn proof_index(&mut self, records: &[DeclRecord]) -> Option<&mut Option<Vec<u8>>> {
        self.proof_target(records)?;
        self.proof_edit.is_none().then_some(&mut self.index_image)
    }

    fn prime_proofs(&mut self) -> Option<&mut Option<heather_elab::decl_record::ProofPrefix>> {
        self.proof_inputs?;
        self.resident.as_ref()?;
        (self.prime_proofs && self.proof_edit.is_none()).then_some(&mut self.pending)
    }

    fn proof_prefix(&mut self) -> Option<&mut Option<heather_elab::decl_record::ProofPrefix>> {
        self.proof_edit.as_ref()?;
        Some(&mut self.resident.as_mut()?.prefix)
    }

    fn checkpoint_bindings(&mut self, restore: bool) {
        let (Some(r), Some(edit)) = (&mut self.resident, &mut self.proof_edit) else { return };
        if restore {
            self.psi_index = r.bindings.snapshot();
            edit.moved.clone_from(&r.moved);
        } else {
            r.prime = None;
            r.retained = None;
            r.edit = Some(ProofEdit { moved: BTreeMap::new(), ..edit.clone() });
            r.bindings = self.psi_index.snapshot();
            r.moved.clone_from(&edit.moved);
        }
    }

    fn lookup_ordered(
        &mut self,
        elab: &Elaborator,
        ordinal: usize,
    ) -> Option<(&DeclRecord, BTreeMap<usize, usize>)> {
        stats::count(Counter::DeclLookups);
        let _validate = stats::guard(Timer::DeclValidate);
        let edit = self.proof_edit.as_mut()?;
        let rec = edit.bundle.records.get(ordinal)?;
        let deps = edit.bundle.dep_slots.get(ordinal)?;
        if ordinal == 0 { edit.moved.clear(); }
        rec.base_psi_len.checked_add(rec.extension.len())?;
        let map = validate_record(elab, &mut self.psi_index, rec, deps, Some(&edit.moved))?;
        Some((rec, map))
    }

    fn ordered_replayed(&mut self, ordinal: usize, base: usize) {
        // A new prerequisite can shift anonymous bindings even if their
        // producer depends only on the verified prefix. Track the current
        // location after every successful replay, including resident hits.
        let Some(edit) = self.proof_edit.as_mut() else { return };
        let rec = &edit.bundle.records[ordinal];
        if base != rec.base_psi_len {
            for i in 0..rec.extension.len() {
                edit.moved.insert(rec.base_psi_len + i, base + i);
            }
        }
    }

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
        stats::count(Counter::DeclLookups);
        // A newly requested target sibling can depend on the very
        // theorem being edited. Erased proofs need not leave a kernel
        // dependency slot, so an out-of-order lookup could hide a cycle.
        // Only the ordered pass may replay target siblings in this mode.
        if self.proof_edit.is_some() && self.proof_inputs.is_some_and(|(inputs, t)| inputs[t].0 == module) {
            return None;
        }
        if self.skip_modules.contains(&module)
            || self.skip_names.and_then(|skip| skip.get(module))
                .is_some_and(|names| slice_matches_any_name(source_slice, names))
        {
            return None;
        }
        if !self.loaded.contains_key(module) {
            let loaded = ModuleRecords::open(
                &self.cache.read_module_path(module), self.freshness, self.cache.limits,
            );
            self.loaded.insert(module.to_owned(), loaded);
        }
        let store = self.loaded.get_mut(module)?.as_mut()?;
        let mut dep_map = BTreeMap::new();
        let mut absent = Vec::new();
        let rec = store.lookup_if(module, source_slice, |deps| {
            let _validate = stats::guard(Timer::DeclValidate);
            self.psi_index.sync(elab);
            let mut unmatched_anonymous = false;
            for slot in deps {
                if let Some(pos) = self.psi_index.find_counterpart(slot) {
                    dep_map.insert(slot.old_abs, pos);
                } else if let Some(key) = &slot.global_key {
                    // A live key with the wrong hash is a real invalidation.
                    if elab.has_global(key) {
                        return None;
                    }
                    absent.push(key.clone());
                } else {
                    // Ask for the item that emitted the binding. Even if
                    // it replays, the anonymous hash must match on retry.
                    unmatched_anonymous = true;
                    if let Some(key) = &slot.owner_hint && absent.last() != Some(key) {
                        absent.push(key.clone());
                    }
                }
            }
            (!unmatched_anonymous || !absent.is_empty()).then_some(())
        })?;
        let _validate = stats::guard(Timer::DeclValidate);
        if elab.item_static_fingerprint(module, source_slice) != rec.static_fingerprint {
            return None;
        }
        if !absent.is_empty() {
            *missing = absent;
            return None;
        }
        Some((rec, dep_map))
    }
}

fn validate_record(
    elab: &Elaborator,
    psi_index: &mut PsiHashIndex,
    rec: &DeclRecord,
    deps: &[DepSlot],
    moved: Option<&BTreeMap<usize, usize>>,
) -> Option<BTreeMap<usize, usize>> {
    // Shadowing declarations and ambient registry additions invalidate replay.
    if elab.item_static_fingerprint(&rec.module, &rec.source) != rec.static_fingerprint {
        return None;
    }
    if deps.is_empty() {
        if psi_index.lazy { psi_index.grow(elab); } else { psi_index.sync(elab); }
    }
    let mut dep_map = BTreeMap::new();
    for slot in deps {
        let preferred = moved.and_then(|positions| positions.get(&slot.old_abs)).copied().unwrap_or(slot.old_abs);
        dep_map.insert(slot.old_abs, psi_index.resolve(elab, slot, preferred)?);
    }
    Some(dep_map)
}

fn compute_dep_slots_one(
    rec: &DeclRecord,
    elab: &Elaborator,
    psi_index: &PsiHashIndex,
) -> Option<Vec<DepSlot>> {
    compute_dep_slots_with(rec, elab, &psi_index.replay_hashes)
}

fn observes_body(rec: &DeclRecord, elab: &Elaborator, pos: usize) -> bool {
    elab.global_module_at(pos) == Some(rec.module.as_str()) || rec.glued_deps.binary_search(&pos).is_ok()
}

fn compute_dep_slots_with(
    rec: &DeclRecord, elab: &Elaborator, hashes: &[ReplayIdentity],
) -> Option<Vec<DepSlot>> {
    collect_dep_slots(rec, elab, |pos, body| hashes.get(pos)?.observed(body))
}

fn collect_dep_slots(
    rec: &DeclRecord,
    elab: &Elaborator,
    mut hash_at: impl FnMut(usize, bool) -> Option<Hash>,
) -> Option<Vec<DepSlot>> {
    let mut slots = Vec::with_capacity(rec.dep_positions.len());
    for &old_abs in &rec.dep_positions {
        let observe_body = observes_body(rec, elab, old_abs);
        let hash = hash_at(old_abs, observe_body)?;
        let global_key = elab.global_key_at(old_abs).map(str::to_string);
        slots.push(DepSlot { old_abs, global_key, owner_hint: None, hash, observe_body });
    }
    Some(slots)
}

fn compute_dep_slots(
    records: &[DeclRecord],
    elab: &Elaborator,
    psi_index: &PsiHashIndex,
) -> Option<Vec<Vec<DepSlot>>> {
    let mut dep_slots: Vec<Vec<DepSlot>> = Vec::with_capacity(records.len());
    for rec in records {
        dep_slots.push(compute_dep_slots_one(rec, elab, psi_index)?);
    }
    Some(dep_slots)
}

// Publish one immutable inode under multiple keys. Link only from
// our private temporary file: a concurrent writer can replace a public
// name between any two operations. Each name changes atomically.
fn publish_bundle(paths: &[PathBuf], bytes: &[u8]) -> std::io::Result<()> {
    let n = TEMP_ID.fetch_add(1, Ordering::Relaxed);
    let tmp = paths[0].with_extension(format!("bundle.tmp.{}.{}", std::process::id(), n));
    let alias = tmp.with_extension(format!("{n}.link"));
    let result = (|| {
        std::fs::write(&tmp, bytes)?;
        for path in paths {
            if std::fs::hard_link(&tmp, &alias).is_ok() {
                std::fs::rename(&alias, path)?;
            } else {
                write_atomic(path, bytes)?;
            }
        }
        Ok(())
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(alias);
    }
    let _ = std::fs::remove_file(tmp);
    result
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

enum BundleIndex {
    Proof(Hash),
    Environment(Hash),
}

#[allow(clippy::too_many_arguments)]
fn encode_bundle(
    semantics: SemanticsIdentity,
    scopes: &[Scope],
    reexport_aliases: &[(String, String, String)],
    warnings: &[Vec<Warning>],
    records: &[DeclRecord],
    dep_slots: &[Vec<DepSlot>],
    index: Option<BundleIndex>,
    limits: ModuleImageLimits,
) -> Option<Vec<u8>> {
    let scopes_bytes = encode_scopes(scopes);

    let mut out = Vec::with_capacity(scopes_bytes.len() + 256);
    let imports = warnings.iter().flatten().any(|w| w.lint == Lint::UnusedImport);
    if let Some(index) = index {
        let (magic, hash) = match index {
            BundleIndex::Proof(hash) => (WITH_PROOF_INDEX, hash),
            BundleIndex::Environment(hash) => (WITH_ENVIRONMENT, hash),
        };
        out.extend_from_slice(magic);
        out.extend_from_slice(&hash);
        out.push(u8::from(imports));
    } else {
        out.extend_from_slice(if imports { WITH_IMPORT_WARNINGS } else { MAGIC });
    }
    out.extend_from_slice(&semantics.bytes());

    put_bytes(&mut out, &scopes_bytes);
    out.extend_from_slice(&(reexport_aliases.len() as u64).to_le_bytes());
    for (f, o, n) in reexport_aliases {
        put_str(&mut out, f);
        put_str(&mut out, o);
        put_str(&mut out, n);
    }
    if imports {
        if warnings.len() != scopes.len() {
            return None;
        }
        for module in warnings {
            let imports: Vec<_> = module.iter().filter(|w| w.lint == Lint::UnusedImport)
                .cloned().collect();
            put_warnings(&mut out, &imports, limits)?;
        }
    }
    encode_record_block(&mut out, records, dep_slots, limits)?;
    let checksum = sha256(&out);
    out.extend_from_slice(&checksum);
    Some(out)
}

fn put_bytes(buf: &mut Vec<u8>, bytes: &[u8]) {
    buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(bytes);
}

fn put_str(buf: &mut Vec<u8>, s: &str) {
    put_bytes(buf, s.as_bytes());
}

fn encode_record_block(
    out: &mut Vec<u8>,
    records: &[DeclRecord],
    dep_slots: &[Vec<DepSlot>],
    limits: ModuleImageLimits,
) -> Option<()> {
    put_bytes(out, &encode_decl_records(records));
    if dep_slots.len() != records.len()
        || records.iter().zip(dep_slots).any(|(rec, slots)| !positions_match(rec, slots))
    {
        return None;
    }
    if !put_shared_slots(out, dep_slots, limits) {
        out.extend_from_slice(&(dep_slots.len() as u64).to_le_bytes());
        for slots in dep_slots {
            out.extend_from_slice(&(slots.len() as u64).to_le_bytes());
            for slot in slots {
                put_dep_slot(out, slot);
            }
        }
    }

    // Warnings per record
    out.extend_from_slice(&(records.len() as u64).to_le_bytes());
    for rec in records {
        put_warnings(out, &rec.warnings, limits)?;
    }

    Some(())
}

// In place of the legacy row count, an impossible count tags a dictionary
// followed by one u32 index per dependency, in record.dep_positions order.
// Single-record payloads keep the old format so the demand cache can still
// validate their slots without decoding any terms.
const SHARED_SLOTS: &[u8; 8] = b"HTHDEP\0\x01";
const MIN_SLOT_BYTES: usize = 8 + 1 + 32 + 1;

fn put_dep_slot(out: &mut Vec<u8>, s: &DepSlot) {
    out.extend_from_slice(&(s.old_abs as u64).to_le_bytes());
    match (&s.global_key, &s.owner_hint) {
        (Some(k), _) => {
            out.push(1);
            put_str(out, k);
        }
        (None, Some(owner)) => {
            out.push(2);
            put_str(out, owner);
        }
        (None, None) => out.push(0),
    }
    out.extend_from_slice(&s.hash);
    out.push(u8::from(s.observe_body));
}

fn put_shared_slots(out: &mut Vec<u8>, rows: &[Vec<DepSlot>], limits: ModuleImageLimits) -> bool {
    if rows.len() < 2 {
        return false;
    }
    // Assign IDs in first-use order, independent of the hash table's seed.
    // One position can have distinct full and interface-opaque identities.
    let mut ids = std::collections::HashMap::new();
    let mut unique = Vec::new();
    let mut refs = Vec::new();
    for slot in rows.iter().flatten() {
        let id = ids.entry(slot).or_insert_with(|| {
            unique.push(slot);
            unique.len() - 1
        });
        refs.push(*id);
    }
    // The size of the smallest slot gives a lower bound on savings.
    if unique.len() > limits.max_sequence || unique.len() > u32::MAX as usize
        || (refs.len() - unique.len()) * MIN_SLOT_BYTES <= refs.len() * 4 + 8
    {
        return false;
    }
    out.extend_from_slice(SHARED_SLOTS);
    out.extend_from_slice(&(unique.len() as u64).to_le_bytes());
    for slot in unique {
        put_dep_slot(out, slot);
    }
    for id in refs {
        out.extend_from_slice(&(id as u32).to_le_bytes());
    }
    true
}

fn put_warnings(out: &mut Vec<u8>, warnings: &[Warning], limits: ModuleImageLimits) -> Option<()> {
    let mut bytes = Vec::new();
    encode_warnings(&mut bytes, warnings, limits).ok()?;
    out.extend_from_slice(&(warnings.len() as u64).to_le_bytes());
    put_bytes(out, &bytes);
    Some(())
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }

    fn size(&mut self) -> Option<usize> {
        usize::try_from(u64::from_le_bytes(self.take(8)?.try_into().ok()?)).ok()
    }

    fn bytes(&mut self) -> Option<&'a [u8]> {
        let len = self.size()?;
        self.take(len)
    }

    fn string(&mut self) -> Option<String> {
        std::str::from_utf8(self.bytes()?).ok().map(str::to_string)
    }
}

fn decode_bundle(bytes: &[u8], limits: ModuleImageLimits) -> Option<LoadedSccBundle> {
    let (mut bundle, r) = decode_header(bytes, limits)?;
    (bundle.records, bundle.dep_slots) = decode_record_block(r.0, limits)?;
    count_bundle(bundle.records.len());
    Some(bundle)
}

// Count each physical decode, including the superseded records read
// from a full snapshot when reconstructing an edit.
fn count_bundle(len: usize) {
    stats::count(Counter::DeclBundlesDecoded);
    stats::count_many(Counter::DeclRecordsDecoded, len as u64);
}

fn decode_header(bytes: &[u8], limits: ModuleImageLimits) -> Option<(LoadedSccBundle, Reader<'_>)> {
    if bytes.len() < MAGIC.len() + 32 + 32 || bytes.len() > limits.max_bytes {
        return None;
    }
    let body_len = bytes.len() - 32;
    if sha256(&bytes[..body_len]) != bytes[body_len..] {
        return None;
    }
    let mut r = Reader(&bytes[..body_len]);
    let magic = r.take(MAGIC.len())?;
    let (proof_index, environment, imports) = match magic {
        m if m == WITH_PROOF_INDEX || m == WITH_ENVIRONMENT => {
            let hash = r.take(32)?.try_into().ok()?;
            let imports = match r.take(1)?[0] { 0 => false, 1 => true, _ => return None };
            if m == WITH_PROOF_INDEX { (Some(hash), None, imports) } else { (None, Some(hash), imports) }
        }
        m if m == MAGIC || m == WITH_IMPORT_WARNINGS => (None, None, m == WITH_IMPORT_WARNINGS),
        _ => return None,
    };
    let sem_bytes: [u8; 32] = r.take(32)?.try_into().ok()?;
    let semantics = SemanticsIdentity::from_bytes(sem_bytes);

    let scopes_bytes = r.bytes()?;
    let scopes = decode_scopes(scopes_bytes, limits).ok()?;

    let alias_count = r.size()?;
    let mut reexport_aliases = Vec::with_capacity(alias_count.min(1024));
    for _ in 0..alias_count {
        reexport_aliases.push((r.string()?, r.string()?, r.string()?));
    }

    let mut import_warnings = Vec::new();
    if imports {
        for _ in &scopes {
            let imports = read_warning_list(&mut r, limits)?;
            if imports.iter().any(|w| w.lint != Lint::UnusedImport) {
                return None;
            }
            import_warnings.push(imports);
        }
    }
    Some((LoadedSccBundle {
        semantics, scopes, reexport_aliases, records: Vec::new(), dep_slots: Vec::new(),
        import_warnings, environment, proof_index,
    }, r))
}

fn decode_record_block(
    body: &[u8],
    limits: ModuleImageLimits,
) -> Option<(Vec<DeclRecord>, Vec<Vec<DepSlot>>)> {
    let mut r = Reader(body);
    let records_bytes = r.bytes()?;
    let mut records = decode_decl_records(records_bytes, limits).ok()?;
    let rows = read_slot_rows(&mut r, limits, records.iter().map(|rec| rec.dep_positions.as_slice()))?;
    read_warnings(r, &mut records, limits)?;
    let dep_slots = match rows {
        SlotRows::Full(slots) => slots,
        SlotRows::Shared(dict, indices) => indices.into_iter().map(|row| {
            row.chunks_exact(4).map(|id| dict[slot_id(id)].clone()).collect()
        }).collect(),
    };
    Some((records, dep_slots))
}

// Keep the bounded, validated index slices borrowed for direct replay.
// Only the incremental provider needs independently owned rows.
enum SlotRows<'a> {
    Full(Vec<Vec<DepSlot>>),
    Shared(Vec<DepSlot>, Vec<&'a [u8]>),
}

fn slot_id(id: &[u8]) -> usize {
    u32::from_le_bytes(id.try_into().expect("four-byte dependency index")) as usize
}

impl SlotRows<'_> {
    fn get(&self, i: usize, j: usize) -> Option<&DepSlot> {
        match self {
            Self::Full(rows) => rows.get(i)?.get(j),
            Self::Shared(dict, rows) => dict.get(slot_id(rows.get(i)?.chunks_exact(4).nth(j)?)),
        }
    }
}

fn read_slot_rows<'a, 'b>(
    r: &mut Reader<'a>, limits: ModuleImageLimits,
    positions: impl ExactSizeIterator<Item = &'b [usize]>,
) -> Option<SlotRows<'a>> {
    if r.0.starts_with(SHARED_SLOTS) {
        r.take(SHARED_SLOTS.len())?;
        let dict = read_dep_slots(r, limits)?;
        let mut budget = limits.max_bytes;
        let mut rows = Vec::with_capacity(positions.len());
        for row in positions {
            rows.push(read_shared_indices(r, &dict, row, &mut budget)?);
        }
        Some(SlotRows::Shared(dict, rows))
    } else {
        if r.size()? != positions.len() { return None; }
        let mut rows = Vec::with_capacity(positions.len());
        for row in positions {
            let slots = read_dep_slots(r, limits)?;
            if !row.iter().copied().eq(slots.iter().map(|s| s.old_abs)) { return None; }
            rows.push(slots);
        }
        Some(SlotRows::Full(rows))
    }
}

fn positions_match(record: &DeclRecord, slots: &[DepSlot]) -> bool {
    record.dep_positions.iter().copied().eq(slots.iter().map(|s| s.old_abs))
}

fn read_shared_indices<'a>(
    r: &mut Reader<'a>, dict: &[DepSlot], positions: &[usize], budget: &mut usize,
) -> Option<&'a [u8]> {
    let indices = r.take(positions.len().checked_mul(4)?)?;
    for (bytes, &pos) in indices.chunks_exact(4).zip(positions) {
        let slot = dict.get(slot_id(bytes))?;
        if slot.old_abs != pos { return None; }
        // Charge expanded bytes before cloning. Otherwise a small block
        // can reference a single very large string millions of times.
        *budget = budget.checked_sub(MIN_SLOT_BYTES)?;
        if let Some(key) = slot.global_key.as_ref().or(slot.owner_hint.as_ref()) {
            *budget = budget.checked_sub(8 + key.len())?;
        }
    }
    Some(indices)
}

fn read_dep_slots(r: &mut Reader<'_>, limits: ModuleImageLimits) -> Option<Vec<DepSlot>> {
    let n = r.size()?;
    if n > limits.max_sequence || n > r.0.len() / MIN_SLOT_BYTES {
        return None;
    }
    let mut slots = Vec::with_capacity(n.min(1024));
    for _ in 0..n {
        let old_abs = r.size()?;
        let (global_key, owner_hint) = match r.take(1)?[0] {
            0 => (None, None),
            1 => (Some(r.string()?), None),
            2 => (None, Some(r.string()?)),
            _ => return None,
        };
        let hash = r.take(32)?.try_into().ok()?;
        let observe_body = match r.take(1)?[0] {
            0 => false,
            1 => true,
            _ => return None,
        };
        slots.push(DepSlot { old_abs, global_key, owner_hint, hash, observe_body });
    }
    Some(slots)
}

fn read_warning_list(r: &mut Reader<'_>, limits: ModuleImageLimits) -> Option<Vec<Warning>> {
    let count = r.size()?;
    let bytes = r.bytes()?;
    if count > limits.max_sequence || count > bytes.len() {
        return None;
    }
    decode_warnings(bytes, count, usize::MAX, limits).ok()
}

fn read_warnings(mut r: Reader<'_>, records: &mut [DeclRecord], limits: ModuleImageLimits) -> Option<()> {
    let w_rec_count = r.size()?;
    if w_rec_count != records.len() {
        return None;
    }
    for rec in records {
        rec.warnings = read_warning_list(&mut r, limits)?;
    }

    if !r.0.is_empty() {
        return None;
    }
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn shared_slots_preserve_modes_positions_and_legacy_blocks() {
        let limits = ModuleImageLimits::default();
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut rec = elab.elab_modules_on_demand(
            &[("demo", "fn one() -> Nat { 1 }", LintProfile::Default)], &[0], None, true,
        ).unwrap().records.pop().unwrap();
        rec.dep_positions = vec![0, 1, 2];
        let row = vec![
            DepSlot { old_abs: 0, global_key: Some("m::g".into()), owner_hint: None, hash: [1; 32], observe_body: false },
            DepSlot { old_abs: 1, global_key: None, owner_hint: Some("owner".into()), hash: [2; 32], observe_body: false },
            DepSlot { old_abs: 2, global_key: None, owner_hint: None, hash: [3; 32], observe_body: true },
        ];
        let records = vec![rec; 4];
        let mut rows = vec![row; 4];
        rows[1][0].observe_body = true;
        rows[2][0].hash = [4; 32];
        rows[3][1].owner_hint = Some("other".into());
        let encode = |n| {
            let mut bytes = Vec::new();
            encode_record_block(&mut bytes, &records[..n], &rows[..n], limits).unwrap();
            bytes
        };
        let single = encode(1);
        let mut r = Reader(&single);
        r.bytes().unwrap();
        assert_eq!(r.size(), Some(1));
        assert_eq!(decode_record_block(&single, limits).unwrap().1, rows[..1]);

        let bytes = encode(4);
        assert_eq!(bytes, encode(4));
        assert_eq!(decode_record_block(&bytes, limits).unwrap().1, rows);
        let mut r = Reader(&bytes);
        r.bytes().unwrap();
        assert_eq!(r.take(8), Some(SHARED_SLOTS.as_slice()));
        let dict = read_dep_slots(&mut r, limits).unwrap();
        assert_eq!(dict.len(), 6);
        let first = bytes.len() - r.0.len();
        // A valid index for the wrong position and an out-of-range index
        // must both miss, even in a block with otherwise intact payloads.
        for id in [1u32, 6] {
            let mut bad = bytes.clone();
            bad[first..first + 4].copy_from_slice(&id.to_le_bytes());
            assert!(decode_record_block(&bad, limits).is_none());
        }
        assert!(decode_record_block(&bytes[..first + 3], limits).is_none());
    }

    #[test]
    fn shared_slot_expansion_has_a_cumulative_byte_limit() {
        let dict = [DepSlot { old_abs: 0, global_key: Some("x".repeat(4096)), owner_hint: None,
            hash: [0; 32], observe_body: true }];
        let mut budget = MIN_SLOT_BYTES + 8 + 4096;
        let mut r = Reader(&[0; 8]);
        assert_eq!(read_shared_indices(&mut r, &dict, &[0], &mut budget).unwrap(), &[0; 4]);
        assert!(read_shared_indices(&mut r, &dict, &[0], &mut budget).is_none());
    }

    #[test]
    fn world_digest_matches_the_original_stream_across_extension_snapshot_and_rollback() {
        fn check(index: &mut PsiHashIndex, elab: &Elaborator) {
            let actual = index.world_digest(elab);
            let mut h = Sha256::new();
            h.update(DOMAIN_WORLD_DIGEST);
            for interface in elab.decl_scope_interfaces() {
                h.update(&(interface.len() as u64).to_le_bytes());
                h.update(&interface);
            }
            h.update(&0u64.to_le_bytes());
            h.update(&(index.slots.len() as u64).to_le_bytes());
            for (pos, &ReplayIdentity { full, .. }) in index.replay_hashes.iter().enumerate() {
                match full {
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
            assert_eq!(actual, h.finish());
            assert_eq!(actual, index.world_digest(elab));
        }
        let mut elab = Elaborator::with_prelude().unwrap();
        let prelude = elab.semantic_image();
        let mut index = PsiHashIndex::new();
        check(&mut index, &elab);
        let mut resumed = index.snapshot();
        let src = "fn zero() -> Nat { 0 }\nfn next(n: Nat) -> Nat { Succ(n) }";
        elab.elab_modules_on_demand(&[("dep", src, LintProfile::Default)], &[0], None, false).unwrap();
        check(&mut index, &elab);
        check(&mut resumed, &elab);
        check(&mut index, &prelude.elaborator());
    }

    #[test]
    fn incremental_index_splits_at_the_first_interface_even_after_a_snapshot() {
        let mut elab = Elaborator::with_prelude().unwrap();
        let mut index = PsiHashIndex::new();
        index.sync(&elab);
        assert!(index.opaque_slots.is_empty());
        let mut resumed = index.snapshot();
        let src = "fn zero() -> Nat { 0 }\ninterface fn inc(n: Nat) -> Nat { Succ(n) }\nfn wrapped(n: Nat) -> Nat { inc(n) }";
        elab.elab_modules_on_demand(&[("dep", src, LintProfile::Default)], &[0], None, false).unwrap();
        resumed.sync(&elab);
        let mut independent = vec![PrefixSlot::Uncomputed; elab.psi().bindings.len()];
        let positions = (0..independent.len()).collect();
        materialize_opaque_slots(elab.psi(), &mut independent, positions, &mut DigestMemo::default(),
            &|at| elab.is_assumption_at(at), &|at| elab.interface_module_at(at).is_some());
        assert_eq!(resumed.opaque_slots, independent);
        assert_ne!(resumed.slots, independent);
    }

    #[test]
    fn lazy_replay_checks_only_the_demanded_hash_and_falls_back_on_movement() {
        let mut elab = Elaborator::with_prelude().unwrap();
        let prelude = elab.semantic_image();
        let src = "interface fn inc(n: Nat) -> Nat { Succ(n) }\nfn spare() -> Nat { 0 }";
        elab.elab_modules_on_demand(&[("dep", src, LintProfile::Default)], &[0], None, false).unwrap();
        let position = |name| (0..elab.psi().bindings.len())
            .find(|&i| elab.global_key_at(i) == Some(name)).unwrap();
        let pos = position("dep::inc");
        let spare = position("dep::spare");
        let mut eager = PsiHashIndex::new();
        eager.sync(&elab);
        let mut slot = DepSlot {
            old_abs: pos, global_key: Some("dep::inc".into()), owner_hint: None,
            hash: eager.opaque_hash_at(pos).unwrap(), observe_body: false,
        };
        let mut lazy = PsiHashIndex::new_lazy();
        assert_eq!(lazy.resolve(&elab, &slot, pos), Some(pos));
        assert_eq!(lazy.indexed, 0);
        assert_eq!(lazy.slots[pos], PrefixSlot::Uncomputed);
        assert_eq!(lazy.opaque_slots[spare], PrefixSlot::Uncomputed);
        let mut resumed = lazy.snapshot();
        slot.observe_body = true;
        assert!(!resumed.matches_at(&elab, &slot, pos));
        slot.hash = eager.hash_at(pos).unwrap();
        assert_eq!(resumed.resolve(&elab, &slot, pos), Some(pos));
        assert_eq!(resumed.indexed, 0);
        assert_eq!(resumed.resolve(&elab, &slot, spare), Some(pos));
        assert_eq!(resumed.indexed, elab.psi().bindings.len());
        assert_eq!(resumed.world_digest(&elab), eager.world_digest(&elab));
        slot.global_key = None;
        assert_eq!(resumed.resolve(&elab, &slot, pos), None);
        let restored = prelude.elaborator();
        assert_eq!(lazy.world_digest(&restored), eager.world_digest(&restored));
        assert!(lazy.lazy);
    }

    #[test]
    fn lazy_capture_and_incremental_replay_keep_unreferenced_bindings_cold() {
        let specs = [("dep", "fn one() -> Nat { 1 }\nfn used() -> Nat { one() }\nfn spare() -> Nat { 2 }", LintProfile::Default)];
        let mut cold = Elaborator::with_prelude().unwrap();
        let out = cold.elab_cyclic_modules_cached(&specs, None, true).unwrap();
        let spare = (0..cold.psi().bindings.len()).find(|&i| cold.global_key_at(i) == Some("dep::spare")).unwrap();
        let mut lazy = PsiHashIndex::new_lazy();
        let slots = lazy.capture(&cold, &out.records).unwrap();
        assert_eq!(slots, PsiHashIndex::new().capture(&cold, &out.records).unwrap());
        assert!(slots.iter().flatten().any(|s| s.global_key.as_deref() == Some("dep::one")));
        assert_eq!(lazy.indexed, 0);
        assert_eq!(lazy.slots[spare], PrefixSlot::Uncomputed);
        let limits = ModuleImageLimits::default();
        let bytes = encode_bundle(
            SemanticsIdentity::current(), &out.scopes, &out.reexport_aliases,
            &out.warnings, &out.records, &slots, None, limits,
        ).unwrap();
        let bundle = decode_bundle(&bytes, limits).unwrap();
        let mut warm = Elaborator::with_prelude().unwrap();
        let mut index = PsiHashIndex::new_lazy();
        let mut provider = IncrementalDeclProvider::new(&bundle, &mut index);
        let replay = warm.elab_cyclic_modules_cached(&specs, Some(&mut provider), true).unwrap();
        assert_eq!(replay.replayed_items, out.records.len());
        assert_eq!(index.capture(&warm, &replay.records).unwrap(), slots);
        assert_eq!(index.indexed, 0);
        assert_eq!(index.slots[spare], PrefixSlot::Uncomputed);
    }

    #[test]
    fn anonymous_matches_preserve_duplicate_positions_only_while_valid() {
        let mut index = PsiHashIndex::new();
        let full = [1; 32];
        let opaque = [2; 32];
        index.by_hash.insert(full, 0);
        index.by_opaque_hash.insert(opaque, 0);
        for anonymous in [true, true, false] {
            index.replay_hashes.push(ReplayIdentity { full: Some(full), opaque: Some(opaque), anonymous });
        }
        for (observe_body, hash) in [(true, full), (false, opaque)] {
            let mut slot = DepSlot {
                old_abs: 1, global_key: None, owner_hint: None, hash, observe_body,
            };
            assert_eq!(index.find_counterpart(&slot), Some(1));
            slot.old_abs = 0;
            assert_eq!(index.find_at(&slot, 1), Some(1));
            assert_eq!(index.find_at(&slot, 2), Some(0)); // named
            assert_eq!(index.find_at(&slot, 3), Some(0)); // absent
            slot.old_abs = 2; // now named
            assert_eq!(index.find_counterpart(&slot), Some(0));
            slot.old_abs = 3; // gone
            assert_eq!(index.find_counterpart(&slot), Some(0));
            slot.old_abs = 1;
            slot.hash = [3; 32];
            assert_eq!(index.find_counterpart(&slot), None);
        }
    }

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

    // The demand for later suspends use_both after its constraints have
    // generated a shared dictionary. Leaking that anonymous binding leaves
    // a hole in the captured records and defeats every subsequent replay.
    #[test]
    fn suspended_linked_constraints_replay_without_binding_gaps() {
        let src = r#"
class PlusL<A>(op: A -> A -> A) { left: A }
class PlusR<A>(op: A -> A -> A) { right: A }
fn use_both<A: PlusL(+) + PlusR(+)>(x: A) -> A { later<A>(x) }
fn later<A>(x: A) -> A { x }
"#;
        let mut cold = Elaborator::with_prelude().unwrap();
        let mut next = cold.psi().bindings.len();
        let specs = [("consumer", src, LintProfile::Default)];
        let outcome = cold.elab_cyclic_modules_cached(&specs, None, true).unwrap();
        for rec in &outcome.records {
            assert_eq!(rec.base_psi_len, next, "gap before {}", rec.item_name);
            next += rec.extension.len();
        }
        assert_eq!(next, cold.psi().bindings.len());

        let mut index = PsiHashIndex::new();
        index.sync(&cold);
        let slots = compute_dep_slots(&outcome.records, &cold, &index).unwrap();
        let limits = ModuleImageLimits::default();
        let bytes = encode_bundle(
            SemanticsIdentity::current(), &outcome.scopes, &outcome.reexport_aliases,
            &outcome.warnings, &outcome.records, &slots, None, limits,
        ).unwrap();
        let bundle = decode_bundle(&bytes, limits).unwrap();
        let mut warm = Elaborator::with_prelude().unwrap();
        let mut replayed = PsiHashIndex::new();
        replay_exact_scc(&mut warm, &bundle, &mut replayed).expect("exact replay");
        assert_eq!(index.world_digest(&cold), replayed.world_digest(&warm));
    }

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
        let mut loaded = cache
            .load_exact(exact_key, ImageFreshness::Exact)
            .expect("exact hit");
        // The native projection should accept the same world, even after
        // rolling back a checksummed snapshot with a wrong late dependency.
        let mut native = Elaborator::with_prelude().unwrap();
        let mut native_index = PsiHashIndex::new();
        let prefix = native.psi().bindings.len();
        let mut bad = loaded.dep_slots.clone();
        bad.iter_mut().flatten().next_back().unwrap().hash[0] ^= 0x80;
        let bytes = encode_bundle(
            SemanticsIdentity::current(), &outcome1.scopes, &outcome1.reexport_aliases,
            &outcome1.warnings, &outcome1.records, &bad, None, cache.limits,
        ).unwrap();
        let corrupt = SccCacheKey([7; 32]);
        write_atomic(&cache.exact_path(corrupt), &bytes).unwrap();
        assert_eq!(cache.try_replay_exact(corrupt, ImageFreshness::Exact, &mut native, &mut native_index), None);
        assert_eq!(native.psi().bindings.len(), prefix);
        assert_eq!(native_index.slots.len(), prefix);
        assert_eq!(cache.try_replay_exact(exact_key, ImageFreshness::Exact, &mut native, &mut native_index), Some(None));
        assert_eq!(native_index.world_digest(&native), psi1.world_digest(&elab1));

        // A rejected late dependency must also roll back the hash index.
        // Retry with a longer, unrelated prefix and check a downstream use.
        let mut moved = Elaborator::with_prelude().unwrap();
        moved.elab_module_source("extra", "fn extra() -> Nat { 42 }").unwrap();
        let base = moved.psi().bindings.len();
        let mut index = PsiHashIndex::new();
        let last = loaded.dep_slots.iter().rposition(|deps| !deps.is_empty()).unwrap();
        let deps = std::mem::take(&mut loaded.dep_slots[last]);
        assert!(replay_exact_scc(&mut moved, &loaded, &mut index).is_err());
        assert_eq!(moved.psi().bindings.len(), base);
        assert_eq!(index.slots.len(), base);
        loaded.dep_slots[last] = deps;
        replay_exact_scc(&mut moved, &loaded, &mut index).expect("relocated replay");
        moved.elab_module_source("client",
            "import m_nat;\nimport m_list;\ntheorem ok(): mnat_is_zero(mlist_len(MNil)) = 1 { refl }\n",
        ).expect("client over relocated SCC");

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

    /// `docs/language/interface-definitions-design.md` §8 & `issues/interface-body-early-cutoff.md`:
    /// editing an `interface fn`'s `Zero` arm replays a client theorem citing
    /// `twice_unfold_Succ` (never glued `twice`), while re-checking both a
    /// closed `refl` that glued `twice` and a theorem declared `unfolding twice`.
    #[test]
    fn interface_body_early_cutoff_replays_open_consumer_and_rechecks_glued_and_unfolding() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-iface-cutoff-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let cache = DeclRecordCache::new(&dir);

        let dep_v1 = "\
fn zero_alt() -> Nat { Zero }
interface fn twice(n: Nat) -> Nat {
    match n {
        Zero => Zero,
        Succ(k) => Succ(Succ(twice(k))),
    }
}
fn unrelated(n: Nat) -> Nat { n }
";
        let consumer_src = "\
import dep;

theorem step(k: Nat): twice(Succ(k)) = Succ(Succ(twice(k))) {
    twice_unfold_Succ(k)
}

theorem closed_zero(): twice(0) = 0 {
    refl
}

theorem unfolded_step(k: Nat): twice(Succ(k)) = Succ(Succ(twice(k))) unfolding twice {
    refl
}
";

        // 1. Cold check: capture records for `dep` and `consumer`.
        let mut elab1 = Elaborator::with_prelude().expect("prelude");
        let mut psi1 = PsiHashIndex::new();
        let specs_v1 = [
            ("dep", dep_v1, LintProfile::Default),
            ("consumer", consumer_src, LintProfile::Default),
        ];
        let out1 = elab1
            .elab_modules_on_demand(&specs_v1, &[0, 1], None, true)
            .unwrap_or_else(|(i, e)| panic!("cold check failed at {i}: {e}"));
        assert_eq!(out1.replayed_items, 0);
        // Verify `glued_deps` recorded for `closed_zero` and `unfolded_step`,
        // and empty for `step`.
        let step_rec = out1
            .records
            .iter()
            .find(|r| r.module == "consumer" && r.item_name == "step")
            .expect("step record");
        let closed_rec = out1
            .records
            .iter()
            .find(|r| r.module == "consumer" && r.item_name == "closed_zero")
            .expect("closed_zero record");
        let unfolded_rec = out1
            .records
            .iter()
            .find(|r| r.module == "consumer" && r.item_name == "unfolded_step")
            .expect("unfolded_step record");
        assert!(
            step_rec.glued_deps.is_empty(),
            "open consumer `step` must not glue `twice`, got {:?}",
            step_rec.glued_deps
        );
        assert!(
            !closed_rec.glued_deps.is_empty(),
            "closed `refl` consumer `closed_zero` must record glued `twice`"
        );
        assert!(
            !unfolded_rec.glued_deps.is_empty(),
            "`unfolding twice` consumer must record `twice` as body-observed"
        );
        cache
            .save_module_records(&out1, &["dep", "consumer"], &elab1, &mut psi1)
            .expect("save records");

        let dep_bundle = cache
            .load_module_records("dep", ImageFreshness::Exact)
            .expect("load dep bundle");
        let cons_bundle = cache
            .load_module_records("consumer", ImageFreshness::Exact)
            .expect("load consumer bundle");

        // 2. Edit `twice`'s `Zero` arm to call `zero_alt()` — kernel body AST
        //    changes (so `full_hash(twice)` changes), while `twice(0)` still
        //    reduces to `0` and `twice_unfold_Succ`'s statement is unchanged.
        //    `step` MUST replay (alongside `dep::zero_alt` + `dep::unrelated`),
        //    while `closed_zero` and `unfolded_step` MUST be re-elaborated & re-gated!
        let dep_v2 = "\
fn zero_alt() -> Nat { Zero }
interface fn twice(n: Nat) -> Nat {
    match n {
        Zero => zero_alt(),
        Succ(k) => Succ(Succ(twice(k))),
    }
}
fn unrelated(n: Nat) -> Nat { n }
";
        let specs_v2 = [
            ("dep", dep_v2, LintProfile::Default),
            ("consumer", consumer_src, LintProfile::Default),
        ];
        let mut elab2 = Elaborator::with_prelude().expect("prelude");
        let mut psi2 = PsiHashIndex::new();
        let mut prov2 =
            IncrementalDeclProvider::from_bundles(vec![&dep_bundle, &cons_bundle], &mut psi2);
        let out2 = elab2
            .elab_modules_on_demand(&specs_v2, &[0, 1], Some(&mut prov2), true)
            .unwrap_or_else(|(i, e)| panic!("v2 check failed at {i}: {e}"));
        // `dep::zero_alt` + `dep::unrelated` + `consumer::step` replay (3 items);
        // `dep::twice`, `consumer::closed_zero`, and `consumer::unfolded_step`
        // re-elaborate (3 items).
        assert_eq!(
            out2.replayed_items, 3,
            "expected dep::zero_alt + dep::unrelated + consumer::step to replay, got replayed={} elaborated={}",
            out2.replayed_items, out2.elaborated_items
        );
        assert_eq!(
            out2.elaborated_items, 3,
            "expected dep::twice + consumer::closed_zero + consumer::unfolded_step to re-elaborate, got {}",
            out2.elaborated_items
        );

        // 3. Edit `twice`'s `Zero` arm so `twice(0) = Succ(Zero)` (breaks `closed_zero`):
        //    `closed_zero` MUST be re-checked and REFUSED (never falsely replayed!).
        let dep_v3 = "\
fn zero_alt() -> Nat { Zero }
interface fn twice(n: Nat) -> Nat {
    match n {
        Zero => Succ(Zero),
        Succ(k) => Succ(Succ(twice(k))),
    }
}
fn unrelated(n: Nat) -> Nat { n }
";
        let specs_v3 = [
            ("dep", dep_v3, LintProfile::Default),
            ("consumer", consumer_src, LintProfile::Default),
        ];
        let mut elab3 = Elaborator::with_prelude().expect("prelude");
        let mut psi3 = PsiHashIndex::new();
        let mut prov3 =
            IncrementalDeclProvider::from_bundles(vec![&dep_bundle, &cons_bundle], &mut psi3);
        let res3 = elab3.elab_modules_on_demand(&specs_v3, &[0, 1], Some(&mut prov3), false);
        assert!(
            res3.is_err(),
            "closed_zero MUST be re-checked and refused when twice's Zero arm changes to Succ(Zero)"
        );

        // 4. And if `consumer` contains ONLY `step`, editing `twice`'s Zero arm
        //    to `Succ(Zero)` STILL replays `step` cleanly!
        let consumer_open_only = "\
import dep;

theorem step(k: Nat): twice(Succ(k)) = Succ(Succ(twice(k))) {
    twice_unfold_Succ(k)
}
";
        let specs_v4 = [
            ("dep", dep_v3, LintProfile::Default),
            ("consumer", consumer_open_only, LintProfile::Default),
        ];
        let mut elab4 = Elaborator::with_prelude().expect("prelude");
        let mut psi4 = PsiHashIndex::new();
        let mut prov4 =
            IncrementalDeclProvider::from_bundles(vec![&dep_bundle, &cons_bundle], &mut psi4);
        let out4 = elab4
            .elab_modules_on_demand(&specs_v4, &[0, 1], Some(&mut prov4), false)
            .unwrap_or_else(|(i, e)| panic!("open-only consumer failed at {i}: {e}"));
        assert_eq!(
            out4.replayed_items, 3,
            "expected dep::zero_alt + dep::unrelated + consumer::step to replay even when Zero arm returns Succ(Zero)"
        );
        assert_eq!(out4.elaborated_items, 1, "only dep::twice should re-elaborate");

        // 5. Verdict-store hit + transitive helper gluing soundness:
        //    - `wrap(n)` is a plain `fn` in `dep` calling `twice(n)`.
        //    - `closed_wrap` proves `wrap(0) = 0` by `refl` (never names `twice`
        //      directly in its syntax, yet glues `twice` transitively!).
        //    - Run once with a real verdict-store `Cache`, then re-elaborate
        //      `closed_wrap` (hitting `Cache::admits`!) and save records again.
        //    - Editing `twice`'s `Zero` arm to `Succ(Zero)` MUST still invalidate
        //      and refuse `closed_wrap` (verdict-store hit preserved gluing!).
        let dep_wrap_v1 = "\
interface fn twice(n: Nat) -> Nat {
    match n {
        Zero => Zero,
        Succ(k) => Succ(Succ(twice(k))),
    }
}
fn wrap(n: Nat) -> Nat { twice(n) }
";
        let dep_wrap_v2 = "\
interface fn twice(n: Nat) -> Nat {
    match n {
        Zero => Succ(Zero),
        Succ(k) => Succ(Succ(twice(k))),
    }
}
fn wrap(n: Nat) -> Nat { twice(n) }
";
        let cons_wrap = "\
import dep;
theorem closed_wrap(): wrap(0) = 0 { refl }
";
        let verdict_dir = dir.join("verdicts");
        let gate = std::sync::Arc::new(crate::Cache::open(verdict_dir).0);
        let mut elab_w1 = Elaborator::with_prelude().expect("prelude");
        elab_w1.set_gate(gate.clone());
        let specs_w1 = [
            ("dep", dep_wrap_v1, LintProfile::Default),
            ("consumer", cons_wrap, LintProfile::Default),
        ];
        let out_w1 = elab_w1
            .elab_modules_on_demand(&specs_w1, &[0, 1], None, true)
            .unwrap_or_else(|(i, e)| panic!("wrap cold failed at {i}: {e}"));
        let cw1 = out_w1
            .records
            .iter()
            .find(|r| r.module == "consumer" && r.item_name == "closed_wrap")
            .expect("closed_wrap record");
        assert!(
            !cw1.glued_deps.is_empty(),
            "transitive gluing through plain helper `wrap` must be recorded in glued_deps"
        );

        // Second fresh run against the SAME verdict store (no DeclRecord replay):
        // `closed_wrap` hits `Cache::admits` without running the kernel, yet must
        // STILL record `glued_deps` via `withheld::observe` on the glued verdict hit!
        let mut elab_w2 = Elaborator::with_prelude().expect("prelude");
        elab_w2.set_gate(gate.clone());
        let mut psi_w2 = PsiHashIndex::new();
        let out_w2 = elab_w2
            .elab_modules_on_demand(&specs_w1, &[0, 1], None, true)
            .unwrap_or_else(|(i, e)| panic!("wrap warm-verdict failed at {i}: {e}"));
        let cw2 = out_w2
            .records
            .iter()
            .find(|r| r.module == "consumer" && r.item_name == "closed_wrap")
            .expect("closed_wrap record after verdict hit");
        assert!(
            !cw2.glued_deps.is_empty(),
            "Cache::admits hit on a glued verdict must preserve glued_deps"
        );
        let cache_w = DeclRecordCache::new(&dir.join("wrap-decls"));
        cache_w
            .save_module_records(&out_w2, &["dep", "consumer"], &elab_w2, &mut psi_w2)
            .expect("save wrap records");
        let dep_wb = cache_w
            .load_module_records("dep", ImageFreshness::Exact)
            .expect("load dep wrap bundle");
        let cons_wb = cache_w
            .load_module_records("consumer", ImageFreshness::Exact)
            .expect("load consumer wrap bundle");

        let specs_w2 = [
            ("dep", dep_wrap_v2, LintProfile::Default),
            ("consumer", cons_wrap, LintProfile::Default),
        ];
        let mut elab_w3 = Elaborator::with_prelude().expect("prelude");
        elab_w3.set_gate(gate);
        let mut psi_w3 = PsiHashIndex::new();
        let mut prov_w3 =
            IncrementalDeclProvider::from_bundles(vec![&dep_wb, &cons_wb], &mut psi_w3);
        let res_w3 = elab_w3.elab_modules_on_demand(&specs_w2, &[0, 1], Some(&mut prov_w3), false);
        assert!(
            res_w3.is_err(),
            "closed_wrap MUST be invalidated and refused when twice's Zero arm changes even after a verdict-store hit"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn decl_record_cache_preserves_export_proofs_and_rejects_check_mode_replay() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-decl-cache-export-proofs-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let src_a = "\
import m_b;
theorem thm_a(): Zero = Zero { refl }
";
        let src_b = "\
import m_a;
theorem thm_b(): Zero = Zero { thm_a() }
";
        let specs = [
            ("m_a", src_a, LintProfile::Default),
            ("m_b", src_b, LintProfile::Default),
        ];

        // 1. Capture in export mode -> exact replay into a fresh export-mode Elaborator
        //    must retain `export_proof` for every theorem in the cyclic SCC!
        let mut elab_exp = Elaborator::with_prelude_for_export().expect("prelude for export");
        let mut psi1 = PsiHashIndex::new();
        let out_exp = elab_exp
            .elab_cyclic_modules_cached(&specs, None, true)
            .unwrap_or_else(|(i, e)| panic!("export cold failed at {i}: {e}"));
        let export_cache = DeclRecordCache::new(&dir.join("export-decls"));
        let key = SccCacheKey::compute(&specs, &psi1.world_digest(&elab_exp), false, false);
        let id = SccId::compute(&specs);
        // Compute key BEFORE elaboration on a fresh elaborator so replay matches.
        let mut elab_exp2 = Elaborator::with_prelude_for_export().expect("prelude for export 2");
        let mut psi2 = PsiHashIndex::new();
        let pre_key = SccCacheKey::compute(&specs, &psi2.world_digest(&elab_exp2), false, false);
        let _ = key;
        export_cache
            .save(pre_key, id, &out_exp, &elab_exp, &mut psi1)
            .expect("save export bundle");
        let bundle = export_cache
            .load_exact(pre_key, ImageFreshness::Exact)
            .expect("load export bundle");
        replay_exact_scc(&mut elab_exp2, &bundle, &mut psi2).expect("replay export SCC");
        let mut found_proofs = 0usize;
        for abs in 0..elab_exp2.psi().bindings.len() {
            if let Some(name) = elab_exp2.global_key_at(abs)
                && (name.ends_with("thm_a") || name.ends_with("thm_b"))
            {
                assert!(
                    elab_exp2.export_proof(abs).is_some(),
                    "replayed theorem `{name}` must retain its export_proof"
                );
                found_proofs += 1;
            }
        }
        assert_eq!(found_proofs, 2, "expected both cyclic theorems to retain export proofs");

        // 2. Capture in normal check mode -> replaying that bundle into an export-mode
        //    Elaborator MUST fail cleanly instead of turning theorems into bodyless axioms!
        let mut elab_chk = Elaborator::with_prelude().expect("prelude");
        let mut psi_chk = PsiHashIndex::new();
        let chk_key = SccCacheKey::compute(&specs, &psi_chk.world_digest(&elab_chk), false, false);
        let out_chk = elab_chk
            .elab_cyclic_modules_cached(&specs, None, true)
            .unwrap_or_else(|(i, e)| panic!("check cold failed at {i}: {e}"));
        let chk_cache = DeclRecordCache::new(&dir.join("check-decls"));
        chk_cache
            .save(chk_key, id, &out_chk, &elab_chk, &mut psi_chk)
            .expect("save check bundle");
        let chk_bundle = chk_cache
            .load_exact(chk_key, ImageFreshness::Exact)
            .expect("load check bundle");
        let mut elab_exp3 = Elaborator::with_prelude_for_export().expect("prelude for export 3");
        let mut psi3 = PsiHashIndex::new();
        let err = replay_exact_scc(&mut elab_exp3, &chk_bundle, &mut psi3);
        assert!(
            err.is_err(),
            "check-mode DeclRecord bundle must NOT replay into an export-mode Elaborator"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn readonly_fallback_serves_exact_latest_stamps_and_module_records() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-decl-ro-fb-{nonce}"));
        let _ = std::fs::remove_dir_all(&dir);
        let ro_root = dir.join("ro");
        let rw_root = dir.join("rw");
        let specs = [
            ("ro_a", "fn f(n: Nat) -> Nat { n }\n", LintProfile::Default),
        ];
        let mut elab = Elaborator::with_prelude().expect("prelude");
        let mut psi = PsiHashIndex::new();
        let digest = psi.world_digest(&elab);
        let key = SccCacheKey::compute(&specs, &digest, false, false);
        let id = SccId::compute(&specs);
        let out = elab
            .elab_cyclic_modules_cached(&specs, None, true)
            .expect("elaborate");

        let ro = DeclRecordCache::new(&ro_root);
        ro.save(key, id, &out, &elab, &mut psi).expect("save ro");
        let mod_key = ModuleCacheKey::from_bytes([0x51u8; 32]);
        let iface = DeclRecordCache::clean_stamp_interface(mod_key);
        ro.save_clean_module_stamp(mod_key, iface).expect("save stamp");
        ro.save_module_records(&out, &["ro_a"], &elab, &mut psi)
            .expect("save module records");

        let rw = DeclRecordCache::new(&rw_root).with_fallback(Some(ro_root.clone()));
        assert!(rw.has_exact(key));
        assert!(rw.load_exact(key, ImageFreshness::Exact).is_some());
        assert!(rw.load_latest(id, ImageFreshness::Exact).is_some());
        assert_eq!(rw.peek_clean_module_interface(mod_key, ImageFreshness::Exact), Some(iface));
        assert!(rw.has_module_records("ro_a", ImageFreshness::Exact));
        assert!(rw.load_module_records("ro_a", ImageFreshness::Exact).is_some());
        // Writable layer stays empty — reads never copy from fallback.
        assert!(!rw_root.exists());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
