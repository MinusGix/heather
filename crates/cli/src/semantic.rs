//! Cache-aware semantic module loading without presentation policy.
//!
//! A module is elaborated over its import closure and nothing else, in the
//! closure's canonical order (`docs/infrastructure/module-dag-design.md`): the session keeps,
//! per module it has finished, that module's identity and canonical world,
//! builds the next module's world from the worlds of its imports, and keys
//! its image by its source and its closure's identities alone. So a module
//! means one thing in every process, whatever else the process loads, and
//! modules that do not import one another can be built apart. An image is
//! loaded into any other world by moving it there; every replay is bounded,
//! kernel-checked or vouched for by the verdict store, and this component
//! never installs the separate trusted declaration cache gate. Diagnostics,
//! warnings and cache notices go back to the caller.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt;
use std::io::Write as _;
use std::ops::Range;
use std::path::PathBuf;
use std::sync::{Arc, Condvar, Mutex, OnceLock};

use heather_cache::merkle::{self, DigestMemo, Hash, PrefixSlot};
use heather_cache::module_image::{
    ImageFreshness, ImageRefusal, LoadedModule, ModuleCacheKey, ModuleImageCache, SemanticsIdentity, SourceKey,
    WorldRecord, WorldReference,
};
use heather_cache::sha256::Sha256;
use heather_elab::{
    ElabError, Elaborator, LintProfile, ModuleDelta, ModuleDependencyIdentity, NameWorld,
    RegistryPart, RelocationTarget, SemanticImage, Warning, WorldHasher, source_identifiers, stats,
};
use heather_kernel::term::{GlobalBinding, GlobalCtx, Term, Type};

use crate::loader::Module;

fn check_image_identity_enabled() -> bool {
    static ENABLED: OnceLock<bool> = OnceLock::new();
    *ENABLED.get_or_init(|| std::env::var_os("HEATHER_KERNEL_SELF_CHECKS").is_some())
}

/// How one declaration `--only` (or a declaration target) named fared, on
/// its own: the module's verdict covers every declaration the pass
/// elaborated, this one only the named one.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OnlyStatus {
    /// Elaborated, and no error of the module is inside it.
    Ok,
    /// Elaborated, and refused: an error of the module is inside it.
    Failed,
    /// Not established: its module was never checked (an import failed
    /// first), or an error of the module points at no declaration.
    NotChecked,
    /// Its module was checked and declares no such name.
    NotFound,
}

impl OnlyStatus {
    pub fn as_str(self) -> &'static str {
        match self {
            OnlyStatus::Ok => "ok",
            OnlyStatus::Failed => "failed",
            OnlyStatus::NotChecked => "not-checked",
            OnlyStatus::NotFound => "not-found",
        }
    }
}

/// The declaration an error is inside, by its span among `src`'s top-level
/// items, else by the name a kernel refusal or an unsolved-goal listing
/// carries.
fn error_decl(error: &ElabError, items: &[(heather_syntax::Span, String)]) -> Option<String> {
    let by_span = error
        .span()
        .and_then(|s| items.iter().find(|(span, _)| span.start <= s.start && s.start < span.end))
        .map(|(_, name)| name.clone());
    by_span.or_else(|| match error {
        ElabError::Kernel { decl, .. } | ElabError::UnsolvedGoals { decl, .. } => Some(decl.clone()),
        _ => None,
    })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CacheNoticeKind {
    LoadRejected,
    ReplayRejected,
    PublishFailed,
    /// An image another build wrote was replayed under
    /// [`ImageFreshness::AcceptStale`]. Kernel-rechecked like any replay; the
    /// notice exists because the current frontend was not exercised on it.
    StaleReplayed,
    /// The module's previous image (for slice replay after an edit) could
    /// not be loaded; the module is elaborated in full.
    PreviousUnusable,
    /// The module was not elaborated: an image of the same source over
    /// another dependency world was moved onto this one, because nothing it
    /// observed changed (`docs/infrastructure/module-interface-cutoff-design.md`), and
    /// replayed like any image. Only under [`ImageFreshness::AcceptStale`];
    /// also reported when such an image is replayed later.
    Relocated,
    /// A relocated image failed its replay; the module is elaborated.
    RelocationRejected,
    /// `--only` named declarations of a module with no previous image, and
    /// the run asked for the fallback ([`SemanticSession::with_only_fallback`]):
    /// the module was checked whole, which stores its image when it checks.
    CheckedWhole,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CacheNotice {
    pub module: String,
    pub kind: CacheNoticeKind,
    pub error: String,
}

impl fmt::Display for CacheNotice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.kind {
            CacheNoticeKind::LoadRejected => write!(
                f,
                "cache: stored module `{}` is unusable ({}) — rebuilding",
                self.module, self.error
            ),
            CacheNoticeKind::ReplayRejected => write!(
                f,
                "cache: stored module `{}` failed semantic replay ({}) — rebuilding",
                self.module, self.error
            ),
            CacheNoticeKind::PublishFailed => {
                write!(f, "cache: could not store module `{}` ({})", self.module, self.error)
            }
            CacheNoticeKind::PreviousUnusable => write!(
                f,
                "cache: the previous image of module `{}` is unusable ({}) — elaborating every declaration",
                self.module, self.error
            ),
            CacheNoticeKind::Relocated => write!(
                f,
                "cache: module `{}` moved from an image of the same source over another dependency world ({}), kernel-rechecked or vouched for by the verdict store; a run without stale images re-elaborates it",
                self.module, self.error
            ),
            CacheNoticeKind::RelocationRejected => write!(
                f,
                "cache: the image of module `{}` moved from another dependency world failed replay ({}) — rebuilding",
                self.module, self.error
            ),
            CacheNoticeKind::CheckedWhole => write!(
                f,
                "cache: module `{}` has no stored image to probe {} in, so it was checked whole; once it checks, its image is stored and the next probe replays the rest",
                self.module, self.error
            ),
            CacheNoticeKind::StaleReplayed => write!(
                f,
                "cache: module `{}` replayed from an image of another build ({}), kernel-rechecked or vouched for by the verdict store; a run without stale images re-elaborates it",
                self.module, self.error
            ),
        }
    }
}

pub struct ModuleOutcome {
    pub errors: Vec<ElabError>,
    pub warnings: Vec<Warning>,
    pub replayed: bool,
    /// Declarations reproduced from the module's previous image after an
    /// edit (`docs/infrastructure/declaration-slice-replay-design.md`); zero when the
    /// module replayed whole or was elaborated from scratch.
    pub replayed_items: usize,
    /// Declarations elaborated because `--only` named them
    /// (`docs/infrastructure/check-only-design.md`); such a module is not published.
    pub forced_items: usize,
    /// Under [`SemanticSession::with_expectations`]: declarations refused as
    /// the module's `expect-error` directives say, the module otherwise
    /// checking. Its errors are then already judged and empty. Zero when the
    /// caller is still to judge `errors` (`docs/infrastructure/module-dag-design.md` §11).
    pub expected_refusals: usize,
    pub notices: Vec<CacheNotice>,
}

/// One module of the world under a module, in that world's order: what
/// relocating a later module needs to know about it
/// (`docs/infrastructure/module-interface-cutoff-design.md`).
struct WorldModule {
    name: String,
    /// Its Ψ positions.
    range: Range<usize>,
    /// Its registry contribution; `None` for the bindings that were in Ψ
    /// before the session's first module (the prelude), which stand in the
    /// registry digest by their content hashes alone.
    registry: Option<Arc<RegistryPart>>,
    /// The digest of [`Self::registry`]'s projection, once taken. `None`
    /// inside when it could not be (an unhashable binding).
    digest: OnceLock<Option<Hash>>,
    /// Content hash → its positions in this module, ascending: how a
    /// reference is found again after the module's bindings moved.
    index: OnceLock<HashMap<Hash, Vec<usize>>>,
}

/// What the world under a module offers its elaboration, beyond the
/// bindings it refers to: the registry digest, and the names, from which
/// the digest of what the module's identifiers and lookups resolve to is
/// taken once the lookups are known.
struct WorldView {
    registry: Hash,
    names: NameWorld,
    identifiers: BTreeSet<String>,
}

/// The outcome of looking for an image of the same source to move.
enum Relocation {
    NoCandidate,
    Refused(String),
    Moved { delta: ModuleDelta, warnings: Vec<Warning>, lookups: Vec<String> },
}

/// Lazily-materialized Merkle hashes over one world's Ψ: avoids hashing all
/// tens of thousands of bindings across every replayed module up front,
/// computing only the bindings actually referenced by non-inert registries,
/// looked-up names, or direct dependency references.
struct WorldMerkle {
    psi: GlobalCtx,
    /// Sorted Ψ positions of declared assumptions (empty for axiom-free worlds).
    assumptions: Vec<usize>,
    slots: Vec<PrefixSlot>,
    digests: DigestMemo,
}

impl WorldMerkle {
    #[inline]
    fn is_assumption_in(assumptions: &[usize], idx: usize) -> bool {
        !assumptions.is_empty() && assumptions.binary_search(&idx).is_ok()
    }

    fn ensure(&mut self, at: usize) -> Option<Hash> {
        let assumptions = &self.assumptions;
        let is_a = |idx: usize| Self::is_assumption_in(assumptions, idx);
        merkle::ensure_index_lazy(&self.psi, &mut self.slots, at, &mut self.digests, &is_a)
    }

    fn ensure_range(&mut self, range: Range<usize>) {
        let seeds: Vec<usize> = range
            .filter(|&i| i < self.slots.len() && self.slots[i] == PrefixSlot::Uncomputed)
            .collect();
        if !seeds.is_empty() {
            let _phase = heather_elab::stats::guard(heather_elab::stats::Timer::MerkleWalk);
            let assumptions = &self.assumptions;
            let is_a = |idx: usize| Self::is_assumption_in(assumptions, idx);
            merkle::materialize_slots(&self.psi, &mut self.slots, seeds, &mut self.digests, &is_a);
        }
    }
}

struct MerkleHasher<'a>(&'a mut WorldMerkle);

impl WorldHasher for MerkleHasher<'_> {
    fn binding(&mut self, abs: usize) -> Option<[u8; 32]> {
        self.0.ensure(abs)
    }

    fn ty(&mut self, scope: usize, t: &Type) -> Option<[u8; 32]> {
        let len = u32::try_from(scope).ok()?;
        let assumptions = &self.0.assumptions;
        let is_a = |idx: usize| WorldMerkle::is_assumption_in(assumptions, idx);
        merkle::type_hash_lazy(&self.0.psi, &mut self.0.slots, len, t, &mut self.0.digests, &is_a)
    }

    fn tm(&mut self, scope: usize, t: &Term) -> Option<[u8; 32]> {
        let len = u32::try_from(scope).ok()?;
        let assumptions = &self.0.assumptions;
        let is_a = |idx: usize| WorldMerkle::is_assumption_in(assumptions, idx);
        merkle::term_hash_lazy(&self.0.psi, &mut self.0.slots, len, t, &mut self.0.digests, &is_a)
    }
}

/// [`WorldHasher`] for an off-spine module whose registry payloads address
/// bindings in the module's own canonical order (`own_to_canon` maps each own
/// position to its position in `merkle`).
struct MappedMerkleHasher<'a> {
    merkle: &'a mut WorldMerkle,
    own_to_canon: &'a [usize],
    own_slots: Vec<PrefixSlot>,
}

impl<'a> MappedMerkleHasher<'a> {
    fn new(merkle: &'a mut WorldMerkle, own_to_canon: &'a [usize]) -> Self {
        let own_slots = own_to_canon
            .iter()
            .map(|&c| merkle.slots.get(c).copied().unwrap_or(PrefixSlot::Poison))
            .collect();
        Self { merkle, own_to_canon, own_slots }
    }
}

impl WorldHasher for MappedMerkleHasher<'_> {
    fn binding(&mut self, abs: usize) -> Option<[u8; 32]> {
        let &canon_abs = self.own_to_canon.get(abs)?;
        let h = self.merkle.ensure(canon_abs);
        if let Some(slot) = self.own_slots.get_mut(abs) {
            *slot = PrefixSlot::from_option(h);
        }
        h
    }

    fn ty(&mut self, scope: usize, t: &Type) -> Option<[u8; 32]> {
        let len = u32::try_from(scope).ok()?;
        let own_to_canon = self.own_to_canon;
        let merkle = &mut *self.merkle;
        merkle::type_hash_mapped(&mut self.own_slots, len, t, &mut |own_idx| {
            let &canon_abs = own_to_canon.get(own_idx)?;
            merkle.ensure(canon_abs)
        })
    }

    fn tm(&mut self, scope: usize, t: &Term) -> Option<[u8; 32]> {
        let len = u32::try_from(scope).ok()?;
        let own_to_canon = self.own_to_canon;
        let merkle = &mut *self.merkle;
        merkle::term_hash_mapped(&mut self.own_slots, len, t, &mut |own_idx| {
            let &canon_abs = own_to_canon.get(own_idx)?;
            merkle.ensure(canon_abs)
        })
    }
}

const BASE_MODULE: &str = "<base>";

/// The canonical order of a module's closure without the module
/// (`docs/infrastructure/module-dag-design.md` §2): `order[..spine]` is the canonical
/// order of its largest import with that import last, so the world under the
/// module extends that import's world by `order[spine..]`.
#[derive(Clone, Default)]
struct Canon {
    order: Arc<Vec<String>>,
    spine: usize,
}

/// What a replayed image's load already knows of it: the stored bytes'
/// digest, and the interface identity, which the load projected from the
/// decoded delta to hold the stored one to it. A module that was elaborated
/// has neither, and its identity is projected when it finishes.
struct Hit {
    content: [u8; 32],
    identity: [u8; 32],
}

/// What the session keeps of a module it has finished, in the module's own
/// canonical coordinates.
struct Finished {
    /// The imports the session had finished when it checked the module, in
    /// name order: the edges its canonical order is taken over.
    imports: Vec<String>,
    canon: Canon,
    /// Its imports, or theirs, did not check, or it did not: no world holds
    /// it, and nothing that imports it is checked.
    failed: bool,
    /// The bindings it adds.
    len: usize,
    /// Its interface hash over its canonical world: what keys its
    /// dependents (§5).
    identity: [u8; 32],
    key: ModuleCacheKey,
    source_len: usize,
    registry: Option<Arc<RegistryPart>>,
    /// The digest of [`Self::registry`]'s projection, position-independent,
    /// once taken.
    digest: OnceLock<Option<Hash>>,
    /// Lazily-materialized content hash per binding, position-independent.
    hashes: Option<Arc<Vec<PrefixSlot>>>,
    /// Its delta over its canonical world, when held; otherwise the store
    /// has it under [`Self::key`].
    delta: Option<Arc<ModuleDelta>>,
    /// The SHA-256 of the stored bytes `delta` was decoded from, when it was
    /// (`replay_key`).
    content: Option<[u8; 32]>,
    /// Number of dependency theorem proofs opened by this module.
    opened_deps_count: usize,
    /// True when checked without consulting an external disk cache.
    verified_in_process: bool,
    /// World record computed or loaded for this module, kept for in-RAM
    /// previous-image reuse in resident mode.
    world_record: Option<Arc<WorldRecord>>,
    /// Warnings & expected refusals retained for `export_hot` when `retain_hot` is set.
    warnings: Vec<Warning>,
    expected_refusals: usize,
    /// The module and the lints it was checked under, while its delta may
    /// still be needed: what elaborates it again when the store has lost
    /// its image ([`SemanticSession::rebuild`]). Dropped with the delta.
    source: Option<(Arc<Module>, LintProfile)>,
    /// The canonical world after it, once built.
    state: Option<Arc<SemanticImage>>,
    /// True when this module was only header-peeked as a tactic-only dependency
    /// (`try_defer_tactic_module`) and has not been checked/replayed yet.
    /// Materialized on demand if a dependent module misses the cache and needs
    /// to elaborate over a tactic world containing this module.
    deferred: bool,
    /// Tactic-only imports of this module when `deferred` is true, so demand
    /// materialization passes the exact in-graph import list.
    deferred_tactics: Vec<String>,
    /// Combined `canon + wide` dependency hashes when this module has
    /// tactic-only imports, so resident `HotCache::previous` keys slice replay
    /// by the full tactic world rather than `canon` alone.
    tactic_keyed: Option<Vec<[u8; 32]>>,
}

impl Finished {
    fn clone_snapshot(&self) -> Self {
        let digest = OnceLock::new();
        if let Some(d) = self.digest.get() {
            let _ = digest.set(*d);
        }
        Self {
            imports: self.imports.clone(),
            canon: self.canon.clone(),
            failed: self.failed,
            len: self.len,
            identity: self.identity,
            key: self.key,
            source_len: self.source_len,
            registry: self.registry.clone(),
            digest,
            hashes: self.hashes.clone(),
            delta: self.delta.clone(),
            content: self.content,
            opened_deps_count: self.opened_deps_count,
            verified_in_process: self.verified_in_process,
            world_record: self.world_record.clone(),
            warnings: self.warnings.clone(),
            expected_refusals: self.expected_refusals,
            source: self.source.clone(),
            state: self.state.clone(),
            deferred: self.deferred,
            deferred_tactics: self.deferred_tactics.clone(),
            tactic_keyed: self.tactic_keyed.clone(),
        }
    }
}

/// The prelude's world: what every canonical world starts from.
#[derive(Clone)]
struct Base {
    image: Arc<SemanticImage>,
    len: usize,
    hashes: Option<Arc<Vec<Option<Hash>>>>,
}

/// A `Send + Sync` immutable snapshot of a [`SemanticSession`]'s finished
/// module state (`done`, `process`, and `base`), allowing resident callers
/// such as `compile-x86` and `write-elf` to fork past an already-loaded
/// prefix of modules in O(1) without re-decoding or relocating `.hmi` images.
pub struct SessionSnapshot {
    process: Vec<(String, Range<usize>)>,
    base: Option<Base>,
    done: Vec<(String, Finished)>,
}

impl SessionSnapshot {
    /// Count of `(states, deltas)` currently retained across finished modules in this snapshot.
    pub fn held(&self) -> (usize, usize) {
        (
            self.done.iter().filter(|(_, f)| f.state.is_some()).count(),
            self.done.iter().filter(|(_, f)| f.delta.is_some()).count(),
        )
    }
}

/// Cross-scope in-RAM cache of deltas produced or verified in this process
/// (`SemanticsIdentity::current()`).
///
/// Used only on a cache miss (after scope-local `HotCache` and disk `--cache-dir`
/// both miss) so separate temporary `--cache-dir`s and uncached `--deny-axioms`
/// runs do not cold-elaborate shared library prefixes like `lib/std` repeatedly.
/// Every reused delta is still replayed through the caller's own `Elaborator` /
/// `KernelGate` and published to the caller's own `--cache-dir` with
/// `replayed: false`, preserving exact per-scope disk and verdict semantics.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct SharedDeltaKey {
    key: ModuleCacheKey,
    review_lints: bool,
    meaning_check: bool,
}

#[derive(Clone)]
struct SharedDeltaEntry {
    canon_order: Vec<String>,
    delta: Arc<ModuleDelta>,
    warnings: Vec<Warning>,
    lookups: Option<Vec<String>>,
}

struct SharedDeltaState {
    entries: HashMap<SharedDeltaKey, (SharedDeltaEntry, u64)>,
    in_flight: HashSet<SharedDeltaKey>,
    fallback_stores: Vec<(PathBuf, ModuleImageCache)>,
    tick: u64,
    max_entries: usize,
}

pub struct SharedDeltaCache {
    state: Mutex<SharedDeltaState>,
    cvar: Condvar,
}

enum SharedDeltaSlot<'a> {
    Hit(SharedDeltaEntry),
    Build(SharedDeltaGuard<'a>),
}

struct SharedDeltaGuard<'a> {
    cache: &'a SharedDeltaCache,
    key: SharedDeltaKey,
    finished: bool,
}

impl SharedDeltaGuard<'_> {
    fn finish(mut self, entry: SharedDeltaEntry) {
        self.finished = true;
        let mut st = self.cache.state.lock().unwrap();
        st.tick += 1;
        let tick = st.tick;
        st.entries.insert(self.key, (entry, tick));
        if st.entries.len() > st.max_entries {
            if let Some(oldest) = st
                .entries
                .iter()
                .min_by_key(|(_, (_, u))| *u)
                .map(|(k, _)| *k)
            {
                st.entries.remove(&oldest);
            }
        }
        st.in_flight.remove(&self.key);
        self.cache.cvar.notify_all();
    }
}

impl Drop for SharedDeltaGuard<'_> {
    fn drop(&mut self) {
        if !self.finished {
            let mut st = self.cache.state.lock().unwrap();
            st.in_flight.remove(&self.key);
            self.cache.cvar.notify_all();
        }
    }
}

impl Default for SharedDeltaCache {
    fn default() -> Self {
        Self::new()
    }
}

impl SharedDeltaCache {
    pub fn new() -> Self {
        Self {
            state: Mutex::new(SharedDeltaState {
                entries: HashMap::new(),
                in_flight: HashSet::new(),
                fallback_stores: Vec::new(),
                tick: 0,
                max_entries: 32,
            }),
            cvar: Condvar::new(),
        }
    }

    pub fn len(&self) -> usize {
        self.state.lock().unwrap().entries.len()
    }

    /// Register a populated on-disk cache directory as a read-only exact-build
    /// fallback for misses in other scopes (e.g. fresh temp `--cache-dir`s).
    /// Every loaded delta is still replayed through the caller's own kernel gate.
    pub fn register_store(&self, dir: PathBuf) {
        let mut st = self.state.lock().unwrap();
        if st.fallback_stores.iter().any(|(p, _)| p == &dir) {
            return;
        }
        if st.fallback_stores.len() >= 16 {
            st.fallback_stores.remove(0);
        }
        let cache = ModuleImageCache::new(dir.clone());
        st.fallback_stores.push((dir, cache));
    }

    fn try_load_fallback(
        &self,
        key: ModuleCacheKey,
        psi: &GlobalCtx,
        src_len: usize,
        freshness: ImageFreshness,
    ) -> Option<(ModuleDelta, Vec<Warning>, Option<Vec<String>>, bool)> {
        let stores: Vec<ModuleImageCache> = {
            let st = self.state.lock().unwrap();
            st.fallback_stores.iter().map(|(_, c)| c.clone()).collect()
        };
        for store in stores {
            if let Ok(Some(loaded)) = store.load(key, psi.clone(), src_len, freshness)
                && (freshness == ImageFreshness::AcceptStale || loaded.stale.is_none())
                && loaded.refusals == 0
            {
                return Some((
                    loaded.delta,
                    loaded.warnings,
                    loaded.world.map(|w| w.lookups),
                    loaded.stale.is_some(),
                ));
            }
        }
        None
    }

    /// Evict oldest cached deltas down to `keep` under memory pressure.
    pub fn trim_to(&self, keep: usize) {
        let mut st = self.state.lock().unwrap();
        while st.entries.len() > keep {
            let Some(oldest) = st
                .entries
                .iter()
                .min_by_key(|(_, (_, u))| *u)
                .map(|(k, _)| *k)
            else {
                break;
            };
            st.entries.remove(&oldest);
        }
    }

    fn contains(&self, key: &SharedDeltaKey) -> bool {
        self.state.lock().unwrap().entries.contains_key(key)
    }

    fn insert_passive(&self, key: SharedDeltaKey, entry: SharedDeltaEntry) {
        let mut st = self.state.lock().unwrap();
        if st.entries.contains_key(&key) {
            return;
        }
        st.tick += 1;
        let tick = st.tick;
        st.entries.insert(key, (entry, tick));
        if st.entries.len() > st.max_entries {
            if let Some(oldest) = st
                .entries
                .iter()
                .min_by_key(|(_, (_, u))| *u)
                .map(|(k, _)| *k)
            {
                st.entries.remove(&oldest);
            }
        }
    }

    fn acquire(&self, key: SharedDeltaKey) -> SharedDeltaSlot<'_> {
        let mut st = self.state.lock().unwrap();
        loop {
            if st.entries.contains_key(&key) {
                st.tick += 1;
                let next_tick = st.tick;
                let (entry, used) = st.entries.get_mut(&key).unwrap();
                *used = next_tick;
                return SharedDeltaSlot::Hit(entry.clone());
            }
            if st.in_flight.contains(&key) {
                st = self.cvar.wait(st).unwrap();
                continue;
            }
            st.in_flight.insert(key);
            return SharedDeltaSlot::Build(SharedDeltaGuard {
                cache: self,
                key,
                finished: false,
            });
        }
    }
}

/// Key for an in-RAM resident module cache hit.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct HotKey {
    key: ModuleCacheKey,
    review_lints: bool,
    meaning_check: bool,
    expectations: bool,
}

/// Previous-version delta kept in RAM for sub-millisecond declaration-slice
/// replay after an edit (avoids reading & decoding the module's `.hmi`).
#[derive(Clone)]
pub struct HotPrevious {
    pub delta: Arc<ModuleDelta>,
    pub world: Option<Arc<WorldRecord>>,
}

#[derive(Clone)]
struct HotModule {
    len: usize,
    identity: [u8; 32],
    content: Option<[u8; 32]>,
    opened_deps_count: usize,
    dep_keys: Option<Vec<ModuleCacheKey>>,
    verified_in_process: bool,
    /// When cached from a disk `--cache-dir`, the `.hmi` path and `(mtime, len)`
    /// at export time so external deletion or corruption invalidates the RAM hit.
    hmi_stamp: Option<(PathBuf, Option<(std::time::SystemTime, u64)>)>,
    registry: Option<Arc<RegistryPart>>,
    digest: Option<Option<Hash>>,
    hashes: Option<Arc<Vec<PrefixSlot>>>,
    delta: Option<Arc<ModuleDelta>>,
    state: Option<Arc<SemanticImage>>,
    world_record: Option<Arc<WorldRecord>>,
    warnings: Vec<Warning>,
    expected_refusals: usize,
    last_used: u64,
    state_used: u64,
}

fn file_stamp(path: &std::path::Path) -> Option<(std::time::SystemTime, u64)> {
    let meta = std::fs::metadata(path).ok()?;
    Some((meta.modified().ok()?, meta.len()))
}

/// Bounded in-RAM cache of checked modules and previous-version deltas shared
/// across requests in a resident daemon or `heather watch` loop.
///
/// Cumulative [`SemanticImage`] worlds (`HotModule::state`) are capped much
/// more tightly (`max_states`) than lightweight per-module metadata/deltas
/// (`max_modules`), so sweeping hundreds of modules keeps 100% resident
/// whole-module hits without pinning hundreds of multi-hundred-MiB worlds.
#[derive(Clone)]
pub struct HotCache {
    modules: HashMap<HotKey, HotModule>,
    previous: HashMap<(String, Vec<[u8; 32]>), (HotPrevious, u64)>,
    tick: u64,
    max_modules: usize,
    max_states: usize,
    max_deltas: usize,
    max_previous: usize,
}

impl Default for HotCache {
    fn default() -> Self {
        Self::new()
    }
}

impl HotCache {
    pub fn new() -> Self {
        Self {
            modules: HashMap::new(),
            previous: HashMap::new(),
            tick: 0,
            max_modules: 1024,
            max_states: 4,
            max_deltas: 48,
            max_previous: 24,
        }
    }

    /// Drop heavy cumulative `SemanticImage` snapshots and disk-backed decoded
    /// `ModuleDelta`s under memory pressure while keeping lightweight
    /// per-module metadata resident for 100% in-RAM whole-module hits.
    pub fn drop_states(&mut self, aggressive: bool) {
        for m in self.modules.values_mut() {
            m.state = None;
            if m.hmi_stamp.is_some() {
                m.delta = None;
                m.world_record = None;
            }
        }
        let keep_prev = if aggressive { 0 } else { 4 };
        if self.previous.len() > keep_prev {
            if keep_prev == 0 {
                self.previous.clear();
            } else {
                let mut order: Vec<(u64, (String, Vec<[u8; 32]>))> =
                    self.previous.iter().map(|(k, (_, t))| (*t, k.clone())).collect();
                order.sort_unstable_by_key(|(t, _)| *t);
                let drop_n = self.previous.len() - keep_prev;
                for (_, k) in order.into_iter().take(drop_n) {
                    self.previous.remove(&k);
                }
            }
        }
    }

    /// Merge entries produced by a concurrent request's local `HotCache`
    /// snapshot back into the shared cache, preserving lazily-hydrated fields
    /// and true recency without scrambling LRU order on untouched entries.
    pub fn merge_from(&mut self, other: HotCache) {
        self.tick = self.tick.max(other.tick);
        for (hot_key, incoming) in other.modules {
            if let Some(existing) = self.modules.get_mut(&hot_key) {
                existing.last_used = existing.last_used.max(incoming.last_used);
                existing.verified_in_process |= incoming.verified_in_process;
                if incoming.hmi_stamp.is_some() {
                    existing.hmi_stamp = incoming.hmi_stamp;
                }
                if existing.content.is_none() && incoming.content.is_some() {
                    existing.content = incoming.content;
                }
                if existing.registry.is_none() && incoming.registry.is_some() {
                    existing.registry = incoming.registry;
                }
                if existing.digest.is_none() && incoming.digest.is_some() {
                    existing.digest = incoming.digest;
                }
                if existing.hashes.is_none() && incoming.hashes.is_some() {
                    existing.hashes = incoming.hashes;
                }
                if existing.delta.is_none() && incoming.delta.is_some() {
                    existing.delta = incoming.delta;
                }
                if existing.state.is_none() && incoming.state.is_some() {
                    existing.state = incoming.state;
                    existing.state_used = existing.state_used.max(incoming.state_used);
                } else if existing.state.is_some() {
                    existing.state_used = existing.state_used.max(incoming.state_used);
                }
                if existing.world_record.is_none() && incoming.world_record.is_some() {
                    existing.world_record = incoming.world_record;
                }
            } else {
                self.modules.insert(hot_key, incoming);
            }
        }
        for (key, (prev, t)) in other.previous {
            match self.previous.get_mut(&key) {
                Some((existing, et)) if t >= *et => {
                    *existing = prev;
                    *et = t;
                }
                Some(_) => {}
                None => {
                    self.previous.insert(key, (prev, t));
                }
            }
        }
        self.evict_if_needed();
    }

    pub fn len(&self) -> usize {
        self.modules.len()
    }

    pub fn states_len(&self) -> usize {
        self.modules.values().filter(|v| v.state.is_some()).count()
    }

    pub fn deltas_len(&self) -> usize {
        self.modules.values().filter(|v| v.delta.is_some()).count()
    }

    pub fn is_empty(&self) -> bool {
        self.modules.is_empty()
    }

    pub fn previous_len(&self) -> usize {
        self.previous.len()
    }

    pub fn previous_snapshot(&self) -> HashMap<(String, Vec<[u8; 32]>), HotPrevious> {
        self.previous.iter().map(|(k, (v, _))| (k.clone(), v.clone())).collect()
    }

    pub fn previous_for(&self, modules: &HashSet<&str>) -> HashMap<(String, Vec<[u8; 32]>), HotPrevious> {
        self.previous
            .iter()
            .filter(|((name, _), _)| modules.contains(name.as_str()))
            .map(|(k, (v, _))| (k.clone(), v.clone()))
            .collect()
    }

    fn evict_if_needed(&mut self) {
        if self.modules.len() > self.max_modules {
            let mut order: Vec<(u64, HotKey)> =
                self.modules.iter().map(|(k, v)| (v.last_used, *k)).collect();
            order.sort_unstable_by_key(|(t, _)| *t);
            let drop_n = self.modules.len() - (self.max_modules * 3 / 4);
            for (_, k) in order.into_iter().take(drop_n) {
                self.modules.remove(&k);
            }
        }
        let state_count = self.modules.values().filter(|v| v.state.is_some()).count();
        if state_count > self.max_states {
            let mut order: Vec<(u64, HotKey)> = self
                .modules
                .iter()
                .filter(|(_, v)| v.state.is_some())
                .map(|(k, v)| (v.state_used, *k))
                .collect();
            order.sort_unstable_by_key(|(t, _)| *t);
            let drop_n = state_count - self.max_states;
            for (_, k) in order.into_iter().take(drop_n) {
                if let Some(m) = self.modules.get_mut(&k) {
                    m.state = None;
                }
            }
        }
        // Bound decoded `ModuleDelta` retention for disk-backed modules:
        // whole-module hot hits still succeed without `delta`, and an off-spine
        // replay after a miss reloads `.hmi` from disk on demand.
        let disk_deltas = self
            .modules
            .values()
            .filter(|v| v.hmi_stamp.is_some() && v.delta.is_some())
            .count();
        if disk_deltas > self.max_deltas {
            let mut order: Vec<(u64, HotKey)> = self
                .modules
                .iter()
                .filter(|(_, v)| v.hmi_stamp.is_some() && v.delta.is_some())
                .map(|(k, v)| (v.last_used, *k))
                .collect();
            order.sort_unstable_by_key(|(t, _)| *t);
            let drop_n = disk_deltas - self.max_deltas;
            for (_, k) in order.into_iter().take(drop_n) {
                if let Some(m) = self.modules.get_mut(&k) {
                    m.delta = None;
                    m.world_record = None;
                }
            }
        }
        if self.previous.len() > self.max_previous {
            let mut order: Vec<(u64, (String, Vec<[u8; 32]>))> =
                self.previous.iter().map(|(k, (_, t))| (*t, k.clone())).collect();
            order.sort_unstable_by_key(|(t, _)| *t);
            let drop_n = self.previous.len() - (self.max_previous * 3 / 4);
            for (_, k) in order.into_iter().take(drop_n) {
                self.previous.remove(&k);
            }
        }
    }
}

/// State for one checked closure.
pub struct SemanticSession {
    images: Option<ModuleImageCache>,
    images_usable: bool,
    freshness: ImageFreshness,
    hits: usize,
    hot_hits: usize,
    stale_hits: usize,
    relocated: usize,
    replayed_items: usize,
    /// Process-local cache of relocated module deltas keyed by source delta
    /// identity, destination prefix length, and normalized `MoveMap`
    /// (`issues/warm-replay-relocate-cost.md`, lever 2). Entries hold a
    /// lightweight placeholder prefix and materialize onto a world via
    /// `ModuleDelta::over_prefix`.
    moved_deltas: HashMap<MovedDeltaKey, Arc<ModuleDelta>>,
    /// World-composition relocations avoided via identity-map `over_prefix` or
    /// a `moved_deltas` cache hit.
    moved_delta_hits: usize,
    /// World-composition relocations that ran `ModuleDelta::relocate` /
    /// `relocate_lazy_sealed`.
    composition_relocations: usize,
    /// Whether the caller's elaborator accumulates every module checked, in
    /// the caller's order (the default: a consumer reads the world it
    /// loaded). Without it the caller's elaborator only configures the
    /// worlds modules are checked in, which saves moving each module into
    /// one more world.
    process_world: bool,
    /// When true (resident daemon / watch mode), finished modules keep their
    /// worlds, deltas, registries, hashes, and warnings until `export_hot`.
    retain_hot: bool,
    /// In-RAM previous-version deltas supplied by a resident `HotCache`.
    hot_previous: HashMap<(String, Vec<[u8; 32]>), HotPrevious>,
    /// Optional cross-scope resident delta cache for avoiding repeated cold
    /// elaboration of shared library prefixes across temporary cache dirs.
    shared_deltas: Option<Arc<SharedDeltaCache>>,
    /// The modules in the caller's elaborator, in order, with their Ψ ranges.
    process: Vec<(String, Range<usize>)>,
    base: Option<Base>,
    done: HashMap<String, Finished>,
    /// `HEATHER_RELOCATION_AUDIT`: under [`ImageFreshness::Exact`], every
    /// module elaborated after a miss is also moved from a candidate image
    /// when one passes, and the two are compared, one line per module
    /// appended here (`docs/infrastructure/module-interface-cutoff-design.md` §5).
    audit: Option<PathBuf>,
    /// `--only`: per module, the declarations to elaborate from source over
    /// a replayed prefix. A module named here is loaded from its previous
    /// image and never published.
    only: BTreeMap<String, BTreeSet<String>>,
    /// The `--only` names the passes met, `module::name`.
    only_met: BTreeSet<String>,
    /// How each `--only` name of a checked module fared (`module::name`).
    only_status: BTreeMap<String, OnlyStatus>,
    /// `--only` over a module with no previous image checks it whole
    /// instead of refusing ([`CacheNoticeKind::CheckedWhole`]).
    only_fallback: bool,
    /// Modules to elaborate fresh from source rather than replaying a cached
    /// image (e.g. the target file under `--review`, since on-disk images do
    /// not key on `review_lints`). Dependencies still replay from cache.
    force_fresh: BTreeSet<String>,
    /// `--expectations`: a module whose refusals all match its directives is
    /// a module that checked, and is published with them
    /// (`docs/infrastructure/module-dag-design.md` §11).
    expectations: bool,
    /// The image the last [`Self::check_in`] replayed, for the module's
    /// [`Finished`].
    hit: Option<Hit>,
    /// World record captured by the last [`Self::check_in`] for `export_hot`.
    last_world_record: Option<Arc<WorldRecord>>,
    /// The rest of the load, once the caller has said what it is
    /// ([`Self::expect_load`]): what each module still to be checked will
    /// need of the finished ones (`docs/infrastructure/module-dag-design.md` §8).
    load: Option<Load>,
    /// Pre-scanned `(src_len, written_and_path_imports, tactic_imports)` from
    /// [`Self::expect_modules`] so `check_module` / `prepare_parallel` avoid
    /// re-running `written_paths` and `leading_imports` over every module source.
    scanned_imports: HashMap<String, (usize, Vec<String>, Vec<String>)>,
}

/// What the modules still to be checked need of the finished ones. A
/// module's world after it (its `state`) is only read when it is a pending
/// module's single spine import (§6); its canonical `delta` is only read when
/// a pending module needs it off-spine (`closure \ ({spine} ∪ closure[spine])`);
/// its lightweight metadata (`registry`, `hashes`, `source`) is read by any
/// pending module whose closure holds it. Each count is of modules still to
/// come; at zero the session drops what the count kept alive.
struct Load {
    /// All module names announced by [`SemanticSession::expect_load`].
    known: HashSet<String>,
    /// Per module of the load not yet checked: its single spine import (if any),
    /// its off-spine closure modules, and its full closure within the load.
    pending: HashMap<String, (Option<String>, Vec<String>, Vec<String>)>,
    /// Per module: how many pending modules have it as their spine import.
    spine_users: HashMap<String, usize>,
    /// Per module: how many pending modules need its delta off-spine.
    off_spine_users: HashMap<String, usize>,
    /// Per module: how many pending modules hold it in their closure.
    holders: HashMap<String, usize>,
}

/// `--only` asked for a module's previous image and there was none: the
/// prefix a probe replays has to have been checked and published once.
///
/// There are two ways to get here and the message says both, because one of
/// them makes the obvious advice unfollowable: a module whose image the store
/// refused — over the decode budget — is checked and re-elaborated on every
/// warm run, so `heather check --cache` succeeds and still leaves nothing to
/// replay (`issues/check-only-no-stored-image.md`).
///
/// Since 2026-09-20 the store leaves a marker when it declines an image, so
/// the two ways are usually *told apart* rather than merely both named:
/// `refusal` is `Some` exactly when this world's last publish was refused on
/// size, and then the message quotes the size and stops advising a re-run
/// that cannot work.
#[derive(Debug)]
pub struct NoPreviousImage {
    pub module: String,
    pub refusal: Option<ImageRefusal>,
}

impl fmt::Display for NoPreviousImage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.refusal {
            Some(refusal) => write!(
                f,
                "--only: module `{}` has no stored image to replay the prefix from because the \
                 store refused it: {}. It was checked; re-running `heather check --cache` will \
                 not help, because the refusal is the image's size and not a missing run. A \
                 module whose image does not fit cannot be probed with --only at all",
                self.module, refusal
            ),
            None => write!(
                f,
                "--only: no stored image of module `{}` over these dependencies to replay the \
                 prefix from. Either it has not been checked with `--cache` over these \
                 dependencies yet — run `heather check --cache` on the file once first — or its \
                 image was refused as too large to store, which that run reports as `cache: could \
                 not store module `{}``; a module whose image does not fit cannot be probed with \
                 --only at all",
                self.module, self.module
            ),
        }
    }
}

impl SemanticSession {
    pub fn new(cache_dir: Option<PathBuf>) -> Self {
        let images = cache_dir.map(ModuleImageCache::new);
        Self {
            images_usable: images.is_some(),
            images,
            freshness: ImageFreshness::Exact,
            hits: 0,
            hot_hits: 0,
            stale_hits: 0,
            relocated: 0,
            replayed_items: 0,
            moved_deltas: HashMap::new(),
            moved_delta_hits: 0,
            composition_relocations: 0,
            process_world: true,
            retain_hot: false,
            hot_previous: HashMap::new(),
            shared_deltas: None,
            process: Vec::new(),
            base: None,
            done: HashMap::new(),
            audit: std::env::var_os("HEATHER_RELOCATION_AUDIT").map(PathBuf::from),
            only: BTreeMap::new(),
            only_met: BTreeSet::new(),
            only_status: BTreeMap::new(),
            only_fallback: false,
            force_fresh: BTreeSet::new(),
            expectations: false,
            hit: None,
            last_world_record: None,
            load: None,
            scanned_imports: HashMap::new(),
        }
    }

    /// Seed the prelude's world directly from a resident snapshot so each
    /// request skips cloning/rehashing the prelude.
    pub fn with_base(
        mut self,
        image: Arc<SemanticImage>,
        len: usize,
        hashes: Option<Arc<Vec<Option<Hash>>>>,
    ) -> Self {
        self.base = Some(Base { image, len, hashes });
        self
    }

    /// Drop cached cumulative [`SemanticImage`] worlds (`f.state`) from all
    /// but the `keep_states` largest finished modules so long native closures
    /// do not pin 100+ redundant worlds in RAM. When `drop_disk_deltas` is
    /// true and a disk store is configured, also drop disk-backed deltas.
    /// Any state or delta dropped here is rebuilt or decoded on demand if a
    /// later module asks for it.
    pub fn trim_states(&mut self, keep_states: usize, drop_disk_deltas: bool) {
        let base_len = self.base.as_ref().map_or(0, |b| b.len);
        let mut with_state: Vec<(String, usize)> = self
            .done
            .iter()
            .filter(|(_, f)| f.state.is_some())
            .map(|(name, f)| {
                let sz = base_len
                    + f.len
                    + f.canon
                        .order
                        .iter()
                        .map(|m| self.done.get(m).map_or(0, |d| d.len))
                        .sum::<usize>();
                (name.clone(), sz)
            })
            .collect();
        if with_state.len() > keep_states {
            with_state.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            for (name, _) in &with_state[keep_states..] {
                if let Some(f) = self.done.get_mut(name) {
                    f.state = None;
                }
            }
        }
        if drop_disk_deltas && self.images.is_some() {
            for f in self.done.values_mut() {
                f.delta = None;
                f.world_record = None;
                f.source = None;
            }
        }
    }

    /// Capture an immutable, `Send + Sync` snapshot of the session's finished
    /// modules and process world so another request can resume from this point.
    pub fn snapshot(&self) -> SessionSnapshot {
        self.snapshot_compact(usize::MAX, false)
    }

    /// Like [`Self::snapshot`], but keeps at most `keep_states` largest
    /// cumulative [`SemanticImage`] worlds (and optionally omits disk-backed
    /// deltas) to bound resident daemon RSS.
    pub fn snapshot_compact(&self, keep_states: usize, drop_disk_deltas: bool) -> SessionSnapshot {
        let base_len = self.base.as_ref().map_or(0, |b| b.len);
        let keep_set: HashSet<&str> = if keep_states == usize::MAX {
            self.done.iter().filter(|(_, f)| f.state.is_some()).map(|(k, _)| k.as_str()).collect()
        } else {
            let mut with_state: Vec<(&str, usize)> = self
                .done
                .iter()
                .filter(|(_, f)| f.state.is_some())
                .map(|(name, f)| {
                    let sz = base_len
                        + f.len
                        + f.canon
                            .order
                            .iter()
                            .map(|m| self.done.get(m).map_or(0, |d| d.len))
                            .sum::<usize>();
                    (name.as_str(), sz)
                })
                .collect();
            with_state.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
            with_state.into_iter().take(keep_states).map(|(k, _)| k).collect()
        };
        let drop_deltas = drop_disk_deltas && self.images.is_some();
        let done = self
            .done
            .iter()
            .map(|(k, v)| {
                let mut f = v.clone_snapshot();
                if !keep_set.contains(k.as_str()) {
                    f.state = None;
                }
                if drop_deltas && !f.deferred {
                    f.delta = None;
                    f.world_record = None;
                    f.source = None;
                }
                (k.clone(), f)
            })
            .collect();
        SessionSnapshot {
            process: self.process.clone(),
            base: self.base.clone(),
            done,
        }
    }

    /// Build a fresh [`SemanticSession`] pre-seeded with `snap`'s finished
    /// modules and process world, sharing all `Arc`-backed images and deltas.
    pub fn from_snapshot(
        snap: &SessionSnapshot,
        cache_dir: Option<PathBuf>,
        freshness: ImageFreshness,
    ) -> Self {
        let mut session = Self::new(cache_dir).with_freshness(freshness);
        session.process = snap.process.clone();
        session.base = snap.base.clone();
        session.done = snap
            .done
            .iter()
            .map(|(k, v)| (k.clone(), v.clone_snapshot()))
            .collect();
        session
    }

    /// Cached prelude binding hashes, if computed during this session.
    pub fn base_hashes(&self) -> Option<Arc<Vec<Option<Hash>>>> {
        self.base.as_ref().and_then(|b| b.hashes.clone())
    }

    /// Retain finished modules' worlds, deltas, registries, hashes, and
    /// warnings so [`Self::export_hot`] can save them to a resident [`HotCache`].
    pub fn retain_hot(mut self) -> Self {
        self.retain_hot = true;
        self
    }

    /// Supply in-RAM previous-version deltas from a resident [`HotCache`],
    /// avoiding disk `.hmi` reads on declaration-slice replay after an edit.
    pub fn with_hot_previous(mut self, previous: HashMap<(String, Vec<[u8; 32]>), HotPrevious>) -> Self {
        self.hot_previous = previous;
        self
    }

    pub fn set_hot_previous(&mut self, previous: HashMap<(String, Vec<[u8; 32]>), HotPrevious>) {
        self.hot_previous = previous;
    }

    /// Attach a cross-scope resident delta cache shared across daemon requests.
    pub fn with_shared_deltas(mut self, shared: Arc<SharedDeltaCache>) -> Self {
        self.shared_deltas = Some(shared);
        self
    }

    /// Modules served directly from an in-RAM [`HotCache`], counted in
    /// [`Self::hits`] too.
    pub fn hot_hits(&self) -> usize {
        self.hot_hits
    }

    /// Export all checked modules from this session into a resident [`HotCache`],
    /// merging lazily-hydrated worlds, deltas, registries, and hashes.
    ///
    /// Iterates in ascending canonical dependency depth so deeper worlds (the
    /// spine parents of edited/checked roots) receive higher recency ticks and
    /// survive `HotCache::max_states` eviction ahead of shallow ancestors.
    pub fn export_hot(&self, hot: &mut HotCache, review_lints: bool, meaning_check: bool) {
        let mut ordered: Vec<(&String, &Finished)> = self.done.iter().collect();
        ordered.sort_by(|(na, a), (nb, b)| a.canon.order.len().cmp(&b.canon.order.len()).then_with(|| na.cmp(nb)));
        for (name, f) in ordered {
            if f.failed || f.deferred {
                continue;
            }
            hot.tick += 1;
            let tick = hot.tick;
            let hot_key = HotKey {
                key: f.key,
                review_lints,
                meaning_check,
                expectations: self.expectations,
            };
            let dep_keys = (f.opened_deps_count > 0).then(|| {
                f.canon.order.iter().map(|m| self.done[m].key).collect::<Vec<_>>()
            });
            let digest = f.digest.get().copied();
            let hmi_stamp = self.images.as_ref().map(|imgs| {
                let p = imgs.path(f.key);
                let st = file_stamp(&p);
                (p, st)
            });
            if let Some(existing) = hot.modules.get_mut(&hot_key) {
                existing.last_used = tick;
                existing.verified_in_process |= f.verified_in_process;
                if hmi_stamp.is_some() {
                    existing.hmi_stamp = hmi_stamp;
                }
                if existing.content.is_none() && f.content.is_some() {
                    existing.content = f.content;
                }
                if existing.registry.is_none() && f.registry.is_some() {
                    existing.registry = f.registry.clone();
                }
                if existing.digest.is_none() && digest.is_some() {
                    existing.digest = digest;
                }
                if existing.hashes.is_none() && f.hashes.is_some() {
                    existing.hashes = f.hashes.clone();
                }
                if existing.delta.is_none() && f.delta.is_some() {
                    existing.delta = f.delta.clone();
                }
                if f.state.is_some() {
                    if existing.state.is_none() {
                        existing.state = f.state.clone();
                    }
                    existing.state_used = tick;
                }
                if existing.world_record.is_none() && f.world_record.is_some() {
                    existing.world_record = f.world_record.clone();
                }
            } else {
                let state_used = if f.state.is_some() { tick } else { 0 };
                hot.modules.insert(
                    hot_key,
                    HotModule {
                        len: f.len,
                        identity: f.identity,
                        content: f.content,
                        opened_deps_count: f.opened_deps_count,
                        dep_keys,
                        verified_in_process: f.verified_in_process,
                        hmi_stamp,
                        registry: f.registry.clone(),
                        digest,
                        hashes: f.hashes.clone(),
                        delta: f.delta.clone(),
                        state: f.state.clone(),
                        world_record: f.world_record.clone(),
                        warnings: f.warnings.clone(),
                        expected_refusals: f.expected_refusals,
                        last_used: tick,
                        state_used,
                    },
                );
            }
            if let Some(delta) = &f.delta {
                let dep_ids: Vec<[u8; 32]> = f
                    .tactic_keyed
                    .clone()
                    .unwrap_or_else(|| f.canon.order.iter().map(|m| self.done[m].identity).collect());
                hot.previous.insert(
                    (name.clone(), dep_ids),
                    (
                        HotPrevious {
                            delta: Arc::clone(delta),
                            world: f.world_record.clone(),
                        },
                        tick,
                    ),
                );
            }
        }
        hot.evict_if_needed();
    }

    /// The modules the caller will check, each with its written imports, so
    /// that the session keeps a finished module's world and delta only while
    /// a module still to come needs them (`docs/infrastructure/module-dag-design.md` §8).
    /// Without it everything finished is kept to the end, which a closure of
    /// the library can afford but a folder of test modules over it cannot
    /// when several such processes run side by side. Imports outside the
    /// list are ignored; a module checked that the list does not name keeps
    /// everything, as before. A world dropped and needed after all is built
    /// again (`state_of`), and a delta decoded again from the store (a
    /// session without one keeps every delta), so a wrong list costs time,
    /// never a verdict.
    pub fn expect_load<'a>(&mut self, modules: impl IntoIterator<Item = (&'a str, &'a [String])>) {
        let direct: HashMap<&str, Vec<&str>> =
            modules.into_iter().map(|(m, imports)| (m, imports.iter().map(String::as_str).collect())).collect();
        fn close<'a>(m: &'a str, direct: &HashMap<&'a str, Vec<&'a str>>, closures: &mut HashMap<&'a str, Vec<&'a str>>) {
            if closures.contains_key(m) {
                return;
            }
            // Marked before the walk, so an import cycle (which the loader
            // refuses) cannot recurse forever here.
            closures.insert(m, Vec::new());
            let mut closure: BTreeSet<&str> = BTreeSet::new();
            for &d in direct[m].iter().filter(|d| direct.contains_key(*d)) {
                close(d, direct, closures);
                closure.insert(d);
                closure.extend(closures[d].iter().copied());
            }
            closures.insert(m, closure.into_iter().collect());
        }
        let mut closures = HashMap::new();
        for &m in direct.keys() {
            close(m, &direct, &mut closures);
        }
        let mut load = Load {
            known: direct.keys().map(|m| (*m).to_string()).collect(),
            pending: HashMap::new(),
            spine_users: HashMap::new(),
            off_spine_users: HashMap::new(),
            holders: HashMap::new(),
        };
        for (&m, imports) in &direct {
            let mut imports: Vec<String> =
                imports.iter().filter(|d| direct.contains_key(*d)).map(|d| d.to_string()).collect();
            imports.sort();
            imports.dedup();
            // Match `canon_over`: the single import with the largest closure
            // (lexicographically smallest on tie) is the only direct import
            // whose `state` `world_before` reads.
            let spine = imports
                .iter()
                .max_by(|a, b| closures[a.as_str()].len().cmp(&closures[b.as_str()].len()).then(b.cmp(a)))
                .cloned();
            if let Some(s) = &spine {
                *load.spine_users.entry(s.clone()).or_default() += 1;
            }
            let spine_closure: Option<&[&str]> = spine.as_deref().map(|s| closures[s].as_slice());
            let mut off_spine: Vec<String> = Vec::new();
            let closure: Vec<String> = closures[m].iter().map(|d| d.to_string()).collect();
            for &d in &closures[m] {
                *load.holders.entry(d.to_string()).or_default() += 1;
                let on_spine = spine.as_deref() == Some(d)
                    || spine_closure.is_some_and(|sc| sc.binary_search(&d).is_ok());
                if !on_spine {
                    *load.off_spine_users.entry(d.to_string()).or_default() += 1;
                    off_spine.push(d.to_string());
                }
            }
            load.pending.insert(m.to_string(), (spine, off_spine, closure));
        }
        self.load = Some(load);
    }

    /// Declare the ordered slice of modules this session will check, deriving
    /// each module's in-slice dependencies from its written, tactic, path, and
    /// implicit `common` imports so finished worlds and deltas are dropped as
    /// soon as nothing remaining in `modules` depends on them.
    pub fn expect_modules(&mut self, modules: &[&crate::loader::Module]) {
        let common_at = modules.iter().position(|m| m.name == heather_elab::COMMON_MODULE);
        let mut seen: HashSet<&str> = HashSet::with_capacity(modules.len());
        let mut imports: Vec<Vec<String>> = Vec::with_capacity(modules.len());
        self.scanned_imports.reserve(modules.len());
        for (i, m) in modules.iter().enumerate() {
            let (base_imps, tactics) = scan_module_imports_known(&m.name, &m.src, |d| seen.contains(d));
            let mut imps = base_imps.clone();
            let common = heather_elab::COMMON_MODULE;
            if common_at.is_some_and(|c| c < i) && m.name != common && !imps.iter().any(|x| x == common) {
                imps.push(common.to_string());
            }
            for t in &tactics {
                if !imps.contains(t) {
                    imps.push(t.clone());
                }
            }
            imps.retain(|d| seen.contains(d.as_str()));
            imports.push(imps);
            self.scanned_imports.insert(m.name.clone(), (m.src.len(), base_imps, tactics));
            seen.insert(m.name.as_str());
        }
        self.expect_load(modules.iter().zip(&imports).map(|(m, i)| (m.name.as_str(), i.as_slice())));
    }

    /// How many finished modules the session holds the world after, and
    /// how many it holds the delta of: what [`Self::expect_load`] lets go.
    pub fn held(&self) -> (usize, usize) {
        (self.done.values().filter(|f| f.state.is_some()).count(), self.done.values().filter(|f| f.delta.is_some()).count())
    }

    fn should_keep_state(&self, name: &str) -> bool {
        if self.retain_hot {
            return true;
        }
        let Some(load) = self.load.as_ref() else { return true };
        if !load.known.contains(name) {
            return true;
        }
        load.spine_users.get(name).is_some_and(|&n| n > 0)
    }

    fn should_keep_delta(&self, name: &str) -> bool {
        if self.retain_hot || self.images.is_none() {
            return true;
        }
        let Some(load) = self.load.as_ref() else { return true };
        if !load.known.contains(name) {
            return true;
        }
        load.off_spine_users.get(name).is_some_and(|&n| n > 0)
    }

    /// `name` has been checked: what it needed of its spine, off-spine deltas,
    /// and closure is no longer needed for it, and what nothing still to come
    /// needs is dropped. The store keeps every image, so a delta dropped here
    /// could be decoded again; the counts make sure it never has to be.
    fn finished_with(&mut self, name: &str) {
        if self.retain_hot {
            return;
        }
        let Some(load) = self.load.as_mut() else { return };
        let Some((spine, off_spine, closure)) = load.pending.remove(name) else { return };
        let mut drop_state = Vec::new();
        let mut drop_delta = Vec::new();
        let mut drop_all = Vec::new();
        if let Some(d) = spine {
            let n = load.spine_users.get_mut(&d).expect("counted");
            *n -= 1;
            if *n == 0 {
                drop_state.push(d);
            }
        }
        for d in off_spine {
            let n = load.off_spine_users.get_mut(&d).expect("counted");
            *n -= 1;
            if *n == 0 {
                drop_delta.push(d);
            }
        }
        for d in closure {
            let n = load.holders.get_mut(&d).expect("counted");
            *n -= 1;
            if *n == 0 {
                drop_all.push(d);
            }
        }
        if load.spine_users.get(name).is_none_or(|&n| n == 0) {
            drop_state.push(name.to_string());
        }
        if load.off_spine_users.get(name).is_none_or(|&n| n == 0) {
            drop_delta.push(name.to_string());
        }
        if load.holders.get(name).is_none_or(|&n| n == 0) {
            drop_all.push(name.to_string());
        }
        for m in drop_state {
            if let Some(f) = self.done.get_mut(&m) {
                f.state = None;
            }
        }
        // The caller's world, when it has one, was moved its own copy of
        // each module and needs nothing of the canonical ones. Without a
        // store a delta is the only copy, so it stays.
        if self.images.is_none() {
            drop_delta.clear();
            drop_all.clear();
        }
        for m in drop_delta {
            if let Some(f) = self.done.get_mut(&m) {
                f.delta = None;
            }
            if !self.process_world || self.process.iter().any(|(n, _)| n == &m) {
                self.moved_deltas.retain(|k, _| k.module != m);
            }
        }
        for m in drop_all {
            if let Some(f) = self.done.get_mut(&m) {
                f.state = None;
                f.delta = None;
                f.registry = None;
                f.hashes = None;
                if !f.deferred {
                    f.source = None;
                }
            }
            self.moved_deltas.retain(|k, _| k.module != m);
        }
    }

    /// `--only`: per module, the declarations to elaborate from source
    /// while the rest of the module replays (`docs/infrastructure/check-only-design.md`).
    pub fn with_only(mut self, only: BTreeMap<String, BTreeSet<String>>) -> Self {
        self.only = only;
        self
    }

    /// A declaration target's `--only` (`heather check list::List::len_append`):
    /// a module with no previous image to replay the prefix from is checked
    /// whole, and says so, rather than refused. A plain `--only` keeps the
    /// refusal (`docs/infrastructure/check-only-design.md` §2).
    pub fn with_only_fallback(mut self, fallback: bool) -> Self {
        self.only_fallback = fallback;
        self
    }

    /// Force a module (typically the target under `--review`) to elaborate
    /// fresh instead of replaying a cached image whose key omits `review_lints`.
    pub fn with_force_fresh(mut self, module: Option<String>) -> Self {
        if let Some(m) = module {
            self.force_fresh.insert(m);
        }
        self
    }

    /// Leave the caller's elaborator out of the checked world: each module
    /// is checked in its own canonical world and only there, and the
    /// elaborator passed to [`Self::check`] is the configuration those
    /// worlds are made with (its gate, width, lints, collectors). For a
    /// driver that reads nothing back from it, like `heather check`.
    pub fn without_process_world(mut self) -> Self {
        self.process_world = false;
        self
    }

    /// Judge each module's errors against its `expect-error` directives
    /// (`crate::expect`) here rather than in the caller, so that a module
    /// refused exactly as it says has an image like any module that checked.
    /// Such an image replays only for a session that judges, and only when
    /// this build wrote it: a refusal is the elaborator's verdict, which no
    /// kernel recheck can reproduce, so the stale lanes elaborate it again.
    pub fn with_expectations(mut self) -> Self {
        self.expectations = true;
        self
    }

    /// Whether a stored image may stand for its module here: one that holds
    /// refusals only for a session that judges them, from this build.
    fn replayable(&self, loaded: &LoadedModule) -> bool {
        loaded.refusals == 0 || (self.expectations && loaded.stale.is_none())
    }

    /// The `--only` names (`module::name`) no pass met — the ones to report
    /// as unknown once every module has been checked.
    pub fn only_unmet(&self) -> Vec<String> {
        self.only
            .iter()
            .flat_map(|(module, names)| names.iter().map(move |n| format!("{module}::{n}")))
            .filter(|full| !self.only_met.contains(full))
            .collect()
    }

    /// How each `--only` name fared on its own, in the order `--only` gave
    /// the modules: `NotChecked` for a module no pass reached.
    pub fn only_statuses(&self) -> Vec<(String, String, OnlyStatus)> {
        self.only
            .iter()
            .flat_map(|(module, names)| names.iter().map(move |n| (module, n)))
            .map(|(module, n)| {
                let status = self.only_status.get(&format!("{module}::{n}")).copied().unwrap_or(OnlyStatus::NotChecked);
                (module.clone(), n.clone(), status)
            })
            .collect()
    }

    /// Judges the `--only` names of `module` from its pass's errors: a name
    /// the pass met is refused when an error is inside it, and stands when
    /// every error is inside another declaration.
    fn judge_only(&mut self, module: &Module, errors: &[ElabError]) {
        let Some(names) = self.only.get(&module.name) else { return };
        let items: Vec<(heather_syntax::Span, String)> = match heather_syntax::parse_file(&module.src) {
            Ok(file) => file
                .items
                .iter()
                .filter_map(|item| match item {
                    heather_syntax::ast::Item::Decl(d) => Some((item.span(), d.name.clone())),
                    _ => None,
                })
                .collect(),
            Err(_) => Vec::new(),
        };
        let refused: Vec<Option<String>> = errors.iter().map(|e| error_decl(e, &items)).collect();
        // A pass that stopped early (a parse error) or never ran (an import
        // failed first) met nothing, and says nothing of what the module
        // declares.
        let ran = errors.is_empty() && !self.done.values().any(|m| m.failed);
        for n in names {
            let full = format!("{}::{n}", module.name);
            let status = if !self.only_met.contains(&full) {
                if ran { OnlyStatus::NotFound } else { OnlyStatus::NotChecked }
            } else if refused.iter().any(|d| d.as_deref() == Some(n.as_str())) {
                OnlyStatus::Failed
            } else if refused.iter().any(Option::is_none) {
                OnlyStatus::NotChecked
            } else {
                OnlyStatus::Ok
            };
            self.only_status.insert(full, status);
        }
    }

    /// Append the exact lane's relocation audit to `path` instead of where
    /// `HEATHER_RELOCATION_AUDIT` points (`None`: no audit).
    pub fn with_audit(mut self, path: Option<PathBuf>) -> Self {
        self.audit = path;
        self
    }

    /// Load the previously cached [`ModuleDelta`] for `module`, relocated onto
    /// `elab`'s current process world so `heather probe` can slice-replay
    /// non-probed declarations even when `elab` holds extra tactic modules or a
    /// different dependency order.
    pub fn load_previous_delta(&self, elab: &Elaborator, module: &Module) -> Option<ModuleDelta> {
        let images = self.images.as_ref()?;
        if !self.images_usable {
            return None;
        }
        let (mut imports, _) = scan_module_imports_known(&module.name, &module.src, |d| self.done.contains_key(d));
        let common = heather_elab::COMMON_MODULE;
        if self.done.contains_key(common) && module.name != common && !imports.iter().any(|m| m == common) {
            imports.push(common.to_string());
        }
        imports.retain(|m| self.done.contains_key(m));
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        let dependencies = ModuleDependencyIdentity::new(canon.order.iter().map(|m| self.done[m].identity).collect());
        let psi = placeholder(self.world_len(&canon.order));
        let loaded = images
            .load_previous(&module.name, &dependencies, psi, self.freshness)
            .ok()??;
        let map = self.move_map(&canon.order, self.process.iter().map(|(n, _)| n.as_str()));
        if map.is_identity(elab.psi().bindings.len()) {
            return loaded.delta.over_prefix(elab.psi().clone());
        }
        loaded
            .delta
            .relocate(RelocationTarget {
                dependency_psi: elab.psi().clone(),
                dependencies,
                map: &mut |a| map.at(a),
            })
            .ok()
    }

    /// Choose how images written by other builds are treated. The default
    /// is [`ImageFreshness::Exact`]; a final verification must keep it.
    pub fn with_freshness(mut self, freshness: ImageFreshness) -> Self {
        self.freshness = freshness;
        self
    }

    pub fn freshness(&self) -> ImageFreshness {
        self.freshness
    }

    /// Modules replayed from images, stale ones included.
    pub fn hits(&self) -> usize {
        self.hits
    }

    /// Modules replayed from images another build wrote.
    pub fn stale_hits(&self) -> usize {
        self.stale_hits
    }

    /// Modules moved from an image of the same source over another
    /// dependency world, counted in [`Self::hits`] too.
    pub fn relocated(&self) -> usize {
        self.relocated
    }

    /// Declarations reproduced from previous images after edits, summed
    /// over the session's modules.
    pub fn replayed_items(&self) -> usize {
        self.replayed_items
    }

    /// World-composition relocations avoided via identity-map `over_prefix` or
    /// the process-local moved-delta cache.
    pub fn moved_delta_hits(&self) -> usize {
        self.moved_delta_hits
    }

    /// World-composition relocations that ran `ModuleDelta::relocate` /
    /// `relocate_lazy_sealed`.
    pub fn composition_relocations(&self) -> usize {
        self.composition_relocations
    }

    /// Tactic-only modules whose checking was skipped via a 192-byte header
    /// peek and never needed materialization (`issues/lazy-closure-module-loading.md`).
    pub fn deferred_tactic_modules(&self) -> usize {
        self.done.values().filter(|f| f.deferred).count()
    }

    /// Header-only deferral for a module reached solely via `import … for tactics;`:
    /// reads only the 192-byte exact-build `.hmi` header to record the module's
    /// interface hash and dependency structure in `self.done` without reading
    /// or hashing the semantic payload, decoding warnings, querying the verdict
    /// gate, or entering `process_world` / `HotCache`.
    ///
    /// Returns `true` when deferred. Returns `false` when no usable exact-build
    /// header exists (cold cache, edited tactic, `--no-cache`, stale build,
    /// failed dependency, or refused image without `--expectations`), in which
    /// case the caller checks the module normally.
    ///
    /// If any downstream module later misses the cache and needs to elaborate
    /// over a tactic world containing this module, `materialize_deferred` checks
    /// it on demand before building that world.
    pub fn try_defer_tactic_module(
        &mut self,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
        src_hash: Option<&[u8; 32]>,
    ) -> bool {
        if !self.images_usable
            || self.force_fresh.contains(&module.name)
            || self.only.contains_key(&module.name)
        {
            return false;
        }
        let cached_scan = self
            .scanned_imports
            .get(&module.name)
            .filter(|(len, _, _)| *len == module.src.len())
            .cloned();
        let (mut imports, cached_tactics): (Vec<String>, Option<Vec<String>>) = match known_imports {
            Some(imps) => (
                imps.iter().filter(|m| self.done.contains_key(*m)).cloned().collect(),
                cached_scan.map(|(_, _, t)| t),
            ),
            None => {
                let (mut base_imps, tactics) = match cached_scan {
                    Some((_, imps, t)) => (imps, t),
                    None => scan_module_imports_known(&module.name, &module.src, |d| self.done.contains_key(d)),
                };
                let common = heather_elab::COMMON_MODULE;
                if self.done.contains_key(common) && module.name != common && !base_imps.iter().any(|m| m == common) {
                    base_imps.push(common.to_string());
                }
                base_imps.retain(|m| self.done.contains_key(m));
                (base_imps, Some(tactics))
            }
        };
        let tactics = match cached_tactics {
            Some(t) => self.split_tactics_from(t, &mut imports),
            None => self.split_tactics(module, &mut imports),
        };
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        let wide = self.tactic_world(&imports, &tactics, &canon);
        if canon
            .order
            .iter()
            .chain(wide.iter().flat_map(|w| w.order.iter()))
            .any(|m| self.done[m].failed)
        {
            return false;
        }
        let keyed = self.key_dependencies(&canon, wide.as_ref());
        let key = match src_hash {
            Some(hash) => ModuleCacheKey::for_source_hash(&module.name, hash, &keyed, lint_profile),
            None => ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile),
        };
        let Some(images) = self.images.as_ref() else {
            return false;
        };
        let Some(header) = stats::timed(stats::Timer::ImageDecode, || {
            images.peek_header(key, self.expectations)
        }) else {
            return false;
        };
        self.scanned_imports.remove(&module.name);
        self.done.insert(
            module.name.clone(),
            Finished {
                imports,
                canon,
                failed: false,
                len: header.binding_count,
                identity: header.interface_hash,
                key,
                source_len: module.src.len(),
                registry: None,
                digest: OnceLock::new(),
                hashes: None,
                delta: None,
                content: None,
                opened_deps_count: header.opened_deps_count,
                verified_in_process: false,
                world_record: None,
                warnings: Vec::new(),
                expected_refusals: header.refusals,
                source: Some((Arc::new(module.clone()), lint_profile)),
                state: None,
                deferred: true,
                deferred_tactics: tactics,
                tactic_keyed: None,
            },
        );
        self.finished_with(&module.name);
        true
    }

    /// Materialize any header-deferred tactic-only modules in `order` (which must
    /// be topologically ordered) before building a world over `order`. Checked
    /// with `process_world = false` so tactic-only modules never enter the
    /// caller's process world (e.g. under `--deny-axioms`).
    fn materialize_deferred(
        &mut self,
        elab: &mut Elaborator,
        order: &[String],
        mut hot: Option<&mut HotCache>,
    ) -> Result<Vec<CacheNotice>, String> {
        let mut notices = Vec::new();
        for m in order {
            let Some(f) = self.done.get(m) else {
                continue;
            };
            if !f.deferred {
                continue;
            }
            let (module, lint_profile) = f
                .source
                .clone()
                .ok_or_else(|| format!("deferred tactic module `{m}` has no retained source"))?;
            let mut known_imports = f.imports.clone();
            for t in &f.deferred_tactics {
                if !known_imports.contains(t) {
                    known_imports.push(t.clone());
                }
            }
            let saved_process_world = std::mem::replace(&mut self.process_world, false);
            let outcome = self.check_held(
                elab,
                &module,
                lint_profile,
                Some(&known_imports),
                None,
                hot.as_deref_mut(),
            );
            self.process_world = saved_process_world;
            notices.extend(outcome.notices);
            if !outcome.errors.is_empty() {
                let first = outcome.errors[0].to_string();
                return Err(format!("tactic-only module `{m}` failed to check: {first}"));
            }
        }
        Ok(notices)
    }

    /// Check or replay the next module, over its import closure alone
    /// (`docs/infrastructure/module-dag-design.md` §2). Every module it imports must have
    /// been given to the session before it; an import the session has not
    /// seen is left to the elaborator to report. A module whose closure holds
    /// a module that did not check is not checked: there is no world to
    /// check it in.
    pub fn check(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
    ) -> ModuleOutcome {
        self.check_with_imports(elab, module, lint_profile, None)
    }

    /// [`Self::check`] when the caller already scanned the module's imports
    /// (e.g. from [`crate::loader::load_graph`]), skipping a redundant scan of
    /// `module.src`.
    pub fn check_with_imports(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
    ) -> ModuleOutcome {
        let outcome = self.check_held(elab, module, lint_profile, known_imports, None, None);
        self.judge_only(module, &outcome.errors);
        self.finished_with(&module.name);
        outcome
    }

    /// Resident-daemon/watch variant of [`Self::check_with_imports`]: reuses a
    /// precomputed source SHA-256 and checks an in-RAM [`HotCache`] before
    /// touching disk or elaborating.
    pub fn check_resident(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
        src_hash: Option<&[u8; 32]>,
        hot: Option<&mut HotCache>,
    ) -> ModuleOutcome {
        let outcome = self.check_held(elab, module, lint_profile, known_imports, src_hash, hot);
        self.judge_only(module, &outcome.errors);
        self.finished_with(&module.name);
        outcome
    }

    /// Fast resident-only probe: tries to resolve `module` purely from
    /// [`HotCache`] without constructing an `Elaborator`. Returns `Some(outcome)`
    /// on a hot hit (or failed dependency), or `None` when a real `Elaborator`
    /// is needed (cache miss or disk-only check).
    #[allow(clippy::too_many_arguments)]
    pub fn try_resident_fast(
        &mut self,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: &[String],
        src_hash: &[u8; 32],
        review_lints: bool,
        meaning_check: bool,
        hot: &mut HotCache,
    ) -> Option<ModuleOutcome> {
        if self.process_world || !self.only.is_empty() {
            return None;
        }
        let mut imports: Vec<String> = known_imports
            .iter()
            .filter(|m| self.done.contains_key(*m))
            .cloned()
            .collect();
        let tactics = self.split_tactics(module, &mut imports);
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        if canon.order.iter().any(|m| self.done[m].deferred) {
            return None;
        }
        let wide = self.tactic_world(&imports, &tactics, &canon);
        let source_len = module.src.len();
        if let Some(failed) =
            canon.order.iter().chain(wide.iter().flat_map(|w| w.order.iter())).find(|m| self.done[*m].failed).cloned()
        {
            self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
            return Some(ModuleOutcome {
                errors: vec![ElabError::Elab {
                    msg: format!(
                        "module `{}` is not checked: its import closure holds `{failed}`, which did not check",
                        module.name
                    ),
                    span: heather_syntax::Span { start: 0, end: 0 },
                }],
                warnings: Vec::new(),
                replayed: false,
                replayed_items: 0,
                forced_items: 0,
                expected_refusals: 0,
                notices: Vec::new(),
            });
        }
        let keyed = self.key_dependencies(&canon, wide.as_ref());
        let key = ModuleCacheKey::for_source_hash(&module.name, src_hash, &keyed, lint_profile);
        let outcome = self.try_hot_hit_flags(
            review_lints,
            meaning_check,
            module,
            lint_profile,
            key,
            &imports,
            &canon,
            hot,
        )?;
        if wide.is_some()
            && let Some(f) = self.done.get_mut(&module.name)
        {
            f.tactic_keyed = Some(keyed.ordered_interface_hashes().to_vec());
        }
        self.finished_with(&module.name);
        Some(outcome)
    }

    fn check_held(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
        src_hash: Option<&[u8; 32]>,
        mut hot: Option<&mut HotCache>,
    ) -> ModuleOutcome {
        // One module scope, so the dump has a per-module row whose total covers
        // the declarations inside it plus the module-level work — parse,
        // imports, decode, replay, publication
        // (`docs/infrastructure/instrumentation-design.md` §3).
        let _module = stats::scope(stats::ScopeKind::Module, &module.name, "");
        // The profile is part of the image key, so the lints the module is
        // elaborated under are the ones it is keyed by.
        elab.set_lint_profile(lint_profile);
        if self.base.is_none() {
            self.base = Some(Base { image: Arc::new(elab.semantic_image()), len: elab.psi().bindings.len(), hashes: None });
        }
        let cached_scan = self
            .scanned_imports
            .remove(&module.name)
            .filter(|(len, _, _)| *len == module.src.len());
        let (mut imports, cached_tactics): (Vec<String>, Option<Vec<String>>) = match known_imports {
            Some(imps) => (
                imps.iter().filter(|m| self.done.contains_key(*m)).cloned().collect(),
                cached_scan.map(|(_, _, t)| t),
            ),
            None => {
                let (mut base_imps, tactics) = match cached_scan {
                    Some((_, imps, t)) => (imps, t),
                    None => scan_module_imports_known(&module.name, &module.src, |d| self.done.contains_key(d)),
                };
                let common = heather_elab::COMMON_MODULE;
                if self.done.contains_key(common) && module.name != common && !base_imps.iter().any(|m| m == common) {
                    base_imps.push(common.to_string());
                }
                base_imps.retain(|m| self.done.contains_key(m));
                (base_imps, Some(tactics))
            }
        };
        let tactics = match cached_tactics {
            Some(t) => self.split_tactics_from(t, &mut imports),
            None => self.split_tactics(module, &mut imports),
        };
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        let wide = self.tactic_world(&imports, &tactics, &canon);
        let source_len = module.src.len();
        let failed_import =
            canon.order.iter().chain(wide.iter().flat_map(|w| w.order.iter())).find(|m| self.done[*m].failed).cloned();
        if let Some(failed) = failed_import {
            self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
            return ModuleOutcome {
                errors: vec![ElabError::Elab {
                    msg: format!(
                        "module `{}` is not checked: its import closure holds `{failed}`, which did not check",
                        module.name
                    ),
                    span: heather_syntax::Span { start: 0, end: 0 },
                }],
                warnings: Vec::new(),
                replayed: false,
                replayed_items: 0,
                forced_items: 0,
                expected_refusals: 0,
                notices: Vec::new(),
            };
        }
        // Defense in depth: if any ordinary dependency in `canon.order` was
        // header-deferred, materialize it before keying or replaying.
        let mut mat_notices = Vec::new();
        if canon.order.iter().any(|m| self.done[m].deferred) {
            match self.materialize_deferred(elab, &canon.order, hot.as_deref_mut()) {
                Ok(n) => mat_notices = n,
                Err(why) => {
                    self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                    return ModuleOutcome {
                        errors: vec![ElabError::Elab { msg: why, span: heather_syntax::Span { start: 0, end: 0 } }],
                        warnings: Vec::new(),
                        replayed: false,
                        replayed_items: 0,
                        forced_items: 0,
                        expected_refusals: 0,
                        notices: Vec::new(),
                    };
                }
            }
        }
        let dependencies =
            ModuleDependencyIdentity::new(canon.order.iter().map(|m| self.done[m].identity).collect());
        let keyed = self.key_dependencies(&canon, wide.as_ref());
        let mut key = match src_hash {
            Some(hash) => ModuleCacheKey::for_source_hash(&module.name, hash, &keyed, lint_profile),
            None => ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile),
        };
        let in_place = wide.is_none()
            && self.process_world
            && self.process.len() == canon.order.len()
            && self.process.iter().zip(canon.order.iter()).all(|((n, _), m)| n == m);

        let force_fresh = self.force_fresh.contains(&module.name);
        // Resident in-RAM hit: zero disk I/O, zero AST decode, zero prelude/world rebuild.
        if !self.process_world && !force_fresh && !self.only.contains_key(&module.name) {
            if let Some(hot_ref) = hot.as_deref_mut()
                && let Some(mut outcome) = self.try_hot_hit(elab, module, lint_profile, key, &imports, &canon, hot_ref)
            {
                if wide.is_some()
                    && let Some(f) = self.done.get_mut(&module.name)
                {
                    f.tactic_keyed = Some(keyed.ordered_interface_hashes().to_vec());
                }
                if !mat_notices.is_empty() {
                    mat_notices.extend(outcome.notices);
                    outcome.notices = mat_notices;
                }
                return outcome;
            }
        }

        // A hit moved straight into the caller's world: the canonical world
        // under the module is needed only to elaborate it.
        if self.process_world && !in_place && self.images_usable && !force_fresh && !self.only.contains_key(&module.name) {
            if let Some(mut outcome) = self.hit_into_process(elab, module, lint_profile, key, &dependencies, &imports, &canon) {
                if !mat_notices.is_empty() {
                    mat_notices.extend(outcome.notices);
                    outcome.notices = mat_notices;
                }
                return outcome;
            }
        }

        // When no process world is requested (e.g. `heather check`), a module
        // whose exact-build image is checksum-verified, opens no dependency
        // proofs, and is vouched for whole by the gate needs neither
        // `world_before` nor AST decoding unless a later cache miss demands it.
        if !self.process_world && self.images_usable && !force_fresh && !self.only.contains_key(&module.name) {
            if let Some(mut outcome) = self.try_vouched_hit(elab, module, lint_profile, key, &imports, &canon) {
                if !mat_notices.is_empty() {
                    mat_notices.extend(outcome.notices);
                    outcome.notices = mat_notices;
                }
                return outcome;
            }
        }

        let source = SourceKey::for_source(&module.name, &module.src, lint_profile);

        let start = elab.psi().bindings.len();
        let (mut outcome, delta, state) = if let Some(wide) = &wide {
            match self.check_over_tactic_world(
                elab,
                module,
                lint_profile,
                &mut key,
                src_hash,
                dependencies,
                &canon,
                wide,
                hot,
            ) {
                Ok(checked) => checked,
                Err(why) => {
                    self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                    return ModuleOutcome {
                        errors: vec![ElabError::Elab { msg: why, span: heather_syntax::Span { start: 0, end: 0 } }],
                        warnings: Vec::new(),
                        replayed: false,
                        replayed_items: 0,
                        forced_items: 0,
                        expected_refusals: 0,
                        notices: mat_notices,
                    };
                }
            }
        } else if in_place {
            let (outcome, delta) = self.check_in(elab, module, lint_profile, key, source, dependencies, &canon);
            let state = delta.as_ref().map(|_| elab.semantic_image());
            (outcome, delta, state)
        } else {
            let mut world = match stats::timed(stats::Timer::ImageRecheck, || self.world_before(elab, &canon)) {
                Ok(world) => world,
                Err(why) => {
                    self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                    return internal_failure(&module.name, why);
                }
            };
            let (outcome, delta) = self.check_in(&mut world, module, lint_profile, key, source, dependencies, &canon);
            let state = delta.as_ref().map(|_| world.semantic_image());
            (outcome, delta, state)
        };
        if !mat_notices.is_empty() {
            mat_notices.extend(outcome.notices);
            outcome.notices = mat_notices;
        }
        let Some(delta) = delta else {
            self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
            return outcome;
        };
        let hit = self.hit.take();
        let world_record = self.last_world_record.take();
        if cfg!(debug_assertions) && check_image_identity_enabled() {
            assert!(
                hit.as_ref().is_none_or(|hit| hit.identity == ModuleImageCache::interface_hash(&delta)),
                "a replayed image's identity is not its delta's projection"
            );
        }
        let opened_deps_count = delta.opened_dependencies_count();
        let tactic_keyed = wide
            .as_ref()
            .map(|w| self.key_dependencies(&canon, Some(w)).ordered_interface_hashes().to_vec());
        let finished = Finished {
            imports,
            canon,
            failed: false,
            len: delta.binding_count(),
            identity: hit.as_ref().map_or_else(|| ModuleImageCache::interface_hash(&delta), |hit| hit.identity),
            key,
            source_len,
            registry: Some(Arc::new(delta.registry_part())),
            digest: OnceLock::new(),
            hashes: None,
            delta: Some(Arc::new(delta)),
            content: hit.map(|hit| hit.content),
            opened_deps_count,
            verified_in_process: !self.images_usable,
            world_record,
            warnings: if self.retain_hot { outcome.warnings.clone() } else { Vec::new() },
            expected_refusals: outcome.expected_refusals,
            source: Some((Arc::new(module.clone()), lint_profile)),
            state: state.map(Arc::new),
            deferred: false,
            deferred_tactics: Vec::new(),
            tactic_keyed,
        };
        self.done.insert(module.name.clone(), finished);
        if self.process_world {
            if !in_place {
                let delta = self.done[&module.name].delta.clone().expect("held");
                if let Err(why) = self.into_process(elab, &module.name, &delta) {
                    self.done.get_mut(&module.name).expect("finished").failed = true;
                    return internal_failure(&module.name, why);
                }
            }
            let end = elab.psi().bindings.len();
            self.process.push((module.name.clone(), start..end));
        }
        outcome
    }

    /// Prepare `module` for concurrent checking on a worker thread when its
    /// import closure has already finished in this session.
    ///
    /// Returns [`ParallelPlan::Done`] if the module resolved immediately (a
    /// failed import or a vouched exact-build cache hit), [`ParallelPlan::Spawn`]
    /// with a self-contained [`PreparedModule`] (`Send`) to execute off-thread,
    /// or [`ParallelPlan::Serial`] for modes that stay on the main session path
    /// (process world, `--only`, stale relocation, audit, or refusing-module
    /// `--expectations` probes).
    pub fn prepare_parallel(
        &mut self,
        elab: &mut Elaborator,
        index: usize,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
        worker_kernel_workers: usize,
    ) -> ParallelPlan {
        self.prepare_parallel_resident(elab, index, module, lint_profile, known_imports, None, None, worker_kernel_workers)
    }

    /// Resident-daemon/watch variant of [`Self::prepare_parallel`]: checks
    /// [`HotCache`] first and attaches any in-RAM [`HotPrevious`] delta to the
    /// spawned [`PreparedModule`].
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_parallel_resident(
        &mut self,
        elab: &mut Elaborator,
        index: usize,
        module: &Module,
        lint_profile: LintProfile,
        known_imports: Option<&[String]>,
        src_hash: Option<&[u8; 32]>,
        mut hot: Option<&mut HotCache>,
        worker_kernel_workers: usize,
    ) -> ParallelPlan {
        if self.process_world
            || !self.only.is_empty()
            || (self.images_usable
                && (self.freshness != ImageFreshness::Exact
                    || self.audit.is_some()
                    || (self.expectations && crate::expect::count(&module.src) > 0)))
        {
            return ParallelPlan::Serial;
        }
        elab.set_lint_profile(lint_profile);
        if self.base.is_none() {
            self.base = Some(Base { image: Arc::new(elab.semantic_image()), len: elab.psi().bindings.len(), hashes: None });
        }
        let cached_scan = self
            .scanned_imports
            .remove(&module.name)
            .filter(|(len, _, _)| *len == module.src.len());
        let (mut imports, tactics): (Vec<String>, Vec<String>) = match known_imports {
            Some(imps) => {
                let mut imps: Vec<String> = imps.iter().filter(|m| self.done.contains_key(*m)).cloned().collect();
                let tactics = match cached_scan {
                    Some((_, _, t)) => self.split_tactics_from(t, &mut imps),
                    None => self.split_tactics(module, &mut imps),
                };
                (imps, tactics)
            }
            None => {
                let (mut base_imps, raw_tactics) = match cached_scan {
                    Some((_, imps, t)) => (imps, t),
                    None => scan_module_imports_known(&module.name, &module.src, |d| self.done.contains_key(d)),
                };
                let common = heather_elab::COMMON_MODULE;
                if self.done.contains_key(common) && module.name != common && !base_imps.iter().any(|m| m == common) {
                    base_imps.push(common.to_string());
                }
                base_imps.retain(|m| self.done.contains_key(m));
                let tactics = self.split_tactics_from(raw_tactics, &mut base_imps);
                (base_imps, tactics)
            }
        };
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        let wide = self.tactic_world(&imports, &tactics, &canon);
        if canon.order.iter().any(|m| self.done[m].deferred) {
            return ParallelPlan::Serial;
        }
        let source_len = module.src.len();
        let failed_import = canon
            .order
            .iter()
            .chain(wide.iter().flat_map(|w| w.order.iter()))
            .find(|m| self.done[*m].failed)
            .cloned();
        if let Some(failed) = failed_import {
            self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
            self.finished_with(&module.name);
            return ParallelPlan::Done(ModuleOutcome {
                errors: vec![ElabError::Elab {
                    msg: format!(
                        "module `{}` is not checked: its import closure holds `{failed}`, which did not check",
                        module.name
                    ),
                    span: heather_syntax::Span { start: 0, end: 0 },
                }],
                warnings: Vec::new(),
                replayed: false,
                replayed_items: 0,
                forced_items: 0,
                expected_refusals: 0,
                notices: Vec::new(),
            });
        }
        let dependencies =
            ModuleDependencyIdentity::new(canon.order.iter().map(|m| self.done[m].identity).collect());
        let mut keyed = self.key_dependencies(&canon, wide.as_ref());
        let mut key = match src_hash {
            Some(hash) => ModuleCacheKey::for_source_hash(&module.name, hash, &keyed, lint_profile),
            None => ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile),
        };
        let force_fresh = self.force_fresh.contains(&module.name);
        if !force_fresh
            && let Some(hot) = hot.as_deref_mut()
            && let Some(outcome) = self.try_hot_hit(elab, module, lint_profile, key, &imports, &canon, hot)
        {
            self.finished_with(&module.name);
            return ParallelPlan::Done(outcome);
        }
        if self.images_usable && !force_fresh {
            if let Some(outcome) = self.try_vouched_hit(elab, module, lint_profile, key, &imports, &canon) {
                self.finished_with(&module.name);
                return ParallelPlan::Done(outcome);
            }
        }
        let mut pre_notices = Vec::new();
        let tactic = if let Some(wide) = wide {
            if wide.order.iter().any(|m| self.done[m].deferred) {
                // If an exact-build image is already on disk (e.g. no verdict
                // gate installed or opened proof deps bypassed `try_vouched_hit`),
                // stay on `check_over_tactic_world` so the hit replays over
                // `canon` without needlessly materializing deferred tactic modules.
                if self.images_usable
                    && !force_fresh
                    && self
                        .images
                        .as_ref()
                        .expect("usable cache")
                        .recorded_interface(key, ImageFreshness::Exact)
                        .is_some()
                {
                    return ParallelPlan::Serial;
                }
                match self.materialize_deferred(elab, &wide.order, hot) {
                    Ok(mat_notices) => pre_notices.extend(mat_notices),
                    Err(why) => {
                        self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                        self.finished_with(&module.name);
                        return ParallelPlan::Done(ModuleOutcome {
                            errors: vec![ElabError::Elab {
                                msg: why,
                                span: heather_syntax::Span { start: 0, end: 0 },
                            }],
                            warnings: Vec::new(),
                            replayed: false,
                            replayed_items: 0,
                            forced_items: 0,
                            expected_refusals: 0,
                            notices: pre_notices,
                        });
                    }
                }
                keyed = self.key_dependencies(&canon, Some(&wide));
                key = match src_hash {
                    Some(hash) => ModuleCacheKey::for_source_hash(&module.name, hash, &keyed, lint_profile),
                    None => ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile),
                };
            }
            let tactic_world = match stats::timed(stats::Timer::ImageRecheck, || self.world_before(elab, &wide)) {
                Ok(world) => world,
                Err(why) => {
                    self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                    self.finished_with(&module.name);
                    return ParallelPlan::Done(internal_failure(&module.name, why));
                }
            };
            let wide_image = tactic_world.semantic_image();
            let wide_dependencies =
                ModuleDependencyIdentity::new(wide.order.iter().map(|m| self.done[m].identity).collect());
            let canon_to_wide = self.move_map(&canon.order, wide.order.iter().map(String::as_str));
            let wide_to_canon = self.move_map(&wide.order, canon.order.iter().map(String::as_str));
            let source_tactic = self.tactic_source_key(module, lint_profile, &canon, Some(&wide));
            Some((
                PreparedTacticWorld {
                    wide_image,
                    wide_dependencies,
                    keyed: keyed.clone(),
                    canon_to_wide,
                    wide_to_canon,
                },
                source_tactic,
            ))
        } else {
            None
        };
        let world = match stats::timed(stats::Timer::ImageRecheck, || self.world_before(elab, &canon)) {
            Ok(world) => world,
            Err(why) => {
                self.done.insert(module.name.clone(), Finished::failed(imports, canon, source_len));
                self.finished_with(&module.name);
                return ParallelPlan::Done(internal_failure(&module.name, why));
            }
        };
        let start = world.psi().bindings.len();
        let world_view = if self.images_usable {
            Some(stats::timed(stats::Timer::ImageRelocate, || self.world_view(&world, &canon)))
        } else {
            None
        };
        let image = world.semantic_image();
        let base_len = self.base.as_ref().expect("base").len;
        let canon_deps: Vec<(String, [u8; 32], Option<[u8; 32]>)> = canon
            .order
            .iter()
            .map(|m| {
                let f = &self.done[m];
                (m.clone(), f.identity, f.content)
            })
            .collect();
        let (tactic, source) = match tactic {
            Some((t, src_key)) => (Some(t), self.images_usable.then_some(src_key)),
            None => (
                None,
                self.images_usable
                    .then(|| SourceKey::for_source(&module.name, &module.src, lint_profile)),
            ),
        };
        let hot_previous = self
            .hot_previous
            .get(&(module.name.clone(), keyed.ordered_interface_hashes().to_vec()))
            .cloned();
        ParallelPlan::Spawn(Box::new(PreparedModule {
            index,
            module: module.clone(),
            lint_profile,
            review_lints: elab.review_lints(),
            meaning_check: elab.meaning_check(),
            force_fresh,
            kernel_workers: worker_kernel_workers,
            theorem_workers: elab.theorem_workers(),
            gate: elab.gate(),
            expectations: self.expectations,
            imports,
            canon_order: canon.order.to_vec(),
            canon_spine: canon.spine,
            canon_deps,
            base_len,
            dependencies,
            key,
            source,
            start,
            image,
            images: self.images_usable.then(|| self.images.as_ref().expect("usable cache").clone()),
            world_view,
            hot_previous,
            shared_deltas: self.shared_deltas.clone(),
            tactic,
            pre_notices,
        }))
    }

    /// Commit the result of a [`PreparedModule::execute`] back into this
    /// session, releasing any dependency worlds that no remaining module needs.
    pub fn commit_parallel(&mut self, done: CompletedModule) -> ModuleOutcome {
        stats::merge_worker(done.stats);
        let canon = Canon { order: Arc::from(done.canon_order), spine: done.canon_spine };
        let source_len = done.module.src.len();
        if done.was_hit {
            self.hits += 1;
        }
        self.replayed_items += done.replayed_items;
        let Some(delta) = done.delta else {
            self.done.insert(done.module.name.clone(), Finished::failed(done.imports, canon, source_len));
            self.finished_with(&done.module.name);
            return done.outcome;
        };
        let identity = done
            .hit
            .as_ref()
            .map_or_else(|| ModuleImageCache::interface_hash(&delta), |hit| hit.identity);
        let opened_deps_count = delta.opened_dependencies_count();
        let finished = Finished {
            imports: done.imports,
            canon,
            failed: false,
            len: delta.binding_count(),
            identity,
            key: done.key,
            source_len,
            registry: Some(Arc::new(delta.registry_part())),
            digest: OnceLock::new(),
            hashes: None,
            delta: Some(Arc::new(delta)),
            content: done.hit.map(|hit| hit.content),
            opened_deps_count,
            verified_in_process: !self.images_usable,
            world_record: done.world_record.map(Arc::new),
            warnings: if self.retain_hot { done.outcome.warnings.clone() } else { Vec::new() },
            expected_refusals: done.outcome.expected_refusals,
            source: Some((Arc::new(done.module.clone()), done.lint_profile)),
            state: done.state.map(Arc::new),
            deferred: false,
            deferred_tactics: Vec::new(),
            tactic_keyed: done.tactic_keyed,
        };
        self.done.insert(done.module.name.clone(), finished);
        self.finished_with(&done.module.name);
        done.outcome
    }

    /// The canonical world `module` was checked over and its importers
    /// build on (`docs/infrastructure/module-dag-design.md` §2), without the module;
    /// `None` for a module the session has not finished.
    pub fn world_of(&self, module: &str) -> Option<Vec<String>> {
        self.done.get(module).map(|f| f.canon.order.to_vec())
    }

    /// Whether `module` was refused only because a module of its import
    /// closure did not check: its one error restates that module's, which a
    /// caller reporting every module has already shown.
    pub fn blocked_by_import(&self, module: &str) -> bool {
        self.done.get(module).is_some_and(|m| m.failed && m.canon.order.iter().any(|d| self.done[d].failed))
    }

    /// Whether checking `module` now would wait for another process that is
    /// building its image (`ModuleImageCache::being_built`). Its imports must
    /// have been checked.
    pub fn built_elsewhere(&self, module: &Module, imports: &[String], lint_profile: LintProfile) -> bool {
        let Some(images) = self.images.as_ref().filter(|_| self.images_usable) else { return false };
        let mut imports: Vec<String> = imports.iter().filter(|m| self.done.contains_key(*m)).cloned().collect();
        let tactics = self.split_tactics(module, &mut imports);
        imports.sort();
        imports.dedup();
        let canon = self.canon_of(&imports);
        let wide = self.tactic_world(&imports, &tactics, &canon);
        if canon.order.iter().chain(wide.iter().flat_map(|w| w.order.iter())).any(|m| self.done[m].failed) {
            return false;
        }
        let keyed = self.key_dependencies(&canon, wide.as_ref());
        images.being_built(ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile))
    }

    /// The canonical order of the closure of a module with these imports
    /// (`docs/infrastructure/module-dag-design.md` §2), from the finished modules' own.
    fn canon_of(&self, imports: &[String]) -> Canon {
        canon_over(imports, &|m| &self.done[m].canon.order, &|m| &self.done[m].imports)
    }

    /// Take `module`'s tactic-only imports (`import m for tactics;`,
    /// issues/tactic-only-imports.md) out of `imports`, which then holds the
    /// imports its canonical world is taken over, and return those the
    /// session has finished, sorted. A tactic-only import is no edge of the
    /// import graph its importers' worlds are built from.
    fn split_tactics(&self, module: &Module, imports: &mut Vec<String>) -> Vec<String> {
        self.split_tactics_from(tactic_imports_of(&module.name, &module.src), imports)
    }

    fn split_tactics_from(&self, tactics: Vec<String>, imports: &mut Vec<String>) -> Vec<String> {
        if tactics.is_empty() {
            return tactics;
        }
        imports.retain(|m| !tactics.contains(m));
        let mut finished: Vec<String> = tactics.into_iter().filter(|m| self.done.contains_key(m)).collect();
        finished.sort();
        finished.dedup();
        finished
    }

    /// The world a module with tactic-only imports is elaborated in: the
    /// canonical world of its imports and its tactic-only imports together.
    /// `None` where that holds no module `canon` does not, and the module is
    /// elaborated over its own world as any other is.
    fn tactic_world(&self, imports: &[String], tactics: &[String], canon: &Canon) -> Option<Canon> {
        if tactics.is_empty() {
            return None;
        }
        let mut all: Vec<String> = imports.iter().chain(tactics).cloned().collect();
        all.sort();
        all.dedup();
        let wide = self.canon_of(&all);
        let held: HashSet<&String> = canon.order.iter().collect();
        wide.order.iter().any(|m| !held.contains(m)).then_some(wide)
    }

    /// What a module's key is taken over: the identities of its canonical
    /// world, and, for a module elaborated over a tactic world, after a mark,
    /// those of the modules only that world holds. Its image is over its own
    /// world, but another tactic may have given it another term
    /// (issues/tactic-only-imports.md).
    fn key_dependencies(&self, canon: &Canon, wide: Option<&Canon>) -> ModuleDependencyIdentity {
        key_dependencies_over(&canon.order, wide.map(|w| &w.order[..]), &|m| self.done[m].identity)
    }

    /// Relocation candidate key for a module with optional tactic-only imports:
    /// binds the exact tactic-only dependency identities (`wide \ canon`) so a
    /// stale relocation only fires when the tactic world itself is unchanged.
    fn tactic_source_key(
        &self,
        module: &Module,
        lint_profile: LintProfile,
        canon: &Canon,
        wide: Option<&Canon>,
    ) -> SourceKey {
        let Some(wide) = wide else {
            return SourceKey::for_source(&module.name, &module.src, lint_profile);
        };
        let held: HashSet<&String> = canon.order.iter().collect();
        let tactic_ids: Vec<[u8; 32]> = wide
            .order
            .iter()
            .filter(|m| !held.contains(m))
            .map(|m| self.done[m].identity)
            .collect();
        SourceKey::for_source_with_tactics(&module.name, &module.src, lint_profile, &tactic_ids)
    }

    /// Check a module with tactic-only imports (issues/tactic-only-imports.md):
    /// replay its image over its own canonical world `canon` where the store
    /// has it, and otherwise elaborate it over the tactic world `wide`, move
    /// the delta onto `canon` and replay it there, which is the world it is
    /// published over and its importers build on. A declaration that cites a
    /// binding only `wide` holds does not move, and the module is refused.
    ///
    /// On a miss (or `--only`), declaration-slice replay reuses unchanged
    /// declarations from a previous image built over the exact same `canon` +
    /// tactic world (`keyed`), relocating that previous `canon` delta onto
    /// `wide` so only edited or forced declarations re-run over `wide` before
    /// the resulting delta moves back onto `canon`. Stale relocation is not
    /// offered such a module.
    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn check_over_tactic_world(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: &mut ModuleCacheKey,
        src_hash: Option<&[u8; 32]>,
        dependencies: ModuleDependencyIdentity,
        canon: &Canon,
        wide: &Canon,
        hot: Option<&mut HotCache>,
    ) -> Result<(ModuleOutcome, Option<ModuleDelta>, Option<SemanticImage>), String> {
        self.hit = None;
        self.last_world_record = None;
        let placed = |why: String| format!("module `{}` could not be placed in its world: {why}", module.name);
        let mut world = stats::timed(stats::Timer::ImageRecheck, || self.world_before(elab, canon)).map_err(placed)?;
        world.set_lint_profile(lint_profile);
        let mut notices = Vec::new();
        let force_fresh = self.force_fresh.contains(&module.name);
        let force = self.only.get(&module.name).cloned();
        if self.images_usable && !force_fresh && force.is_none() {
            let images = self.images.as_ref().expect("usable images have a cache");
            let decoded = stats::timed(stats::Timer::ImageDecode, || {
                images.load(*key, world.psi().clone(), module.src.len(), self.freshness)
            });
            match decoded.map(|loaded| loaded.filter(|l| self.replayable(l))) {
                Ok(Some(loaded)) => {
                    let replay =
                        self.replay_key_for(&canon.order, &loaded.content, loaded.delta.opened_dependencies_count());
                    match stats::timed(stats::Timer::ImageRecheck, || {
                        world.replay_module_delta_keyed(&loaded.delta, &dependencies, replay.as_ref())
                    }) {
                        Ok(()) => {
                            if let (Some(gate), Some(rkey)) = (world.gate(), replay.as_ref())
                                && loaded.stale.is_none()
                            {
                                gate.replay_accepted(rkey);
                            }
                            self.hits += 1;
                            self.hit = Some(Hit { content: loaded.content, identity: loaded.interface_hash });
                            self.note_stale(&module.name, loaded.stale, &mut notices);
                            let outcome = ModuleOutcome {
                                errors: Vec::new(),
                                warnings: loaded.warnings,
                                replayed: true,
                                replayed_items: 0,
                                forced_items: 0,
                                expected_refusals: loaded.refusals,
                                notices,
                            };
                            let state = world.semantic_image();
                            return Ok((outcome, Some(loaded.delta), Some(state)));
                        }
                        Err(error) => notices.push(CacheNotice {
                            module: module.name.clone(),
                            kind: CacheNoticeKind::ReplayRejected,
                            error: error.to_string(),
                        }),
                    }
                }
                Ok(None) => {}
                Err(error) => notices.push(CacheNotice {
                    module: module.name.clone(),
                    kind: CacheNoticeKind::LoadRejected,
                    error: error.to_string(),
                }),
            }
        }
        let start = world.psi().bindings.len();
        let refusing = self.images_usable && self.expectations && crate::expect::count(&module.src) > 0;
        let mut world_view_pair = if self.images_usable {
            let (wm, mut merkle) = stats::timed(stats::Timer::ImageRelocate, || self.world_view(&world, canon));
            let view = stats::timed(stats::Timer::ImageRelocate, || observe_world(&wm, &mut merkle, &world, module));
            Some((wm, merkle, view))
        } else {
            None
        };
        let mut source = self.tactic_source_key(module, lint_profile, canon, Some(wide));
        let mut audited = None;
        if self.images_usable
            && !force_fresh
            && force.is_none()
            && !refusing
            && let Some((wm, merkle, Some(view))) = world_view_pair.as_mut()
        {
            match self.freshness {
                ImageFreshness::AcceptStale => {
                    match stats::timed(stats::Timer::ImageRelocate, || {
                        self.relocation(wm, merkle, &world, module, source, &dependencies, view, false)
                    }) {
                        Relocation::Moved { delta, warnings, lookups } => match stats::timed(stats::Timer::ImageRecheck, || {
                            world.replay_module_delta(&delta, &dependencies)
                        }) {
                            Ok(()) => {
                                self.hits += 1;
                                self.relocated += 1;
                                notices.push(CacheNotice {
                                    module: module.name.clone(),
                                    kind: CacheNoticeKind::Relocated,
                                    error: "registries and the names it wrote unchanged".into(),
                                });
                                let record = world_record(wm, merkle, start, &delta, view, lookups);
                                save_world_hashes(&mut self.done, wm, &merkle.slots);
                                let keyed = self.key_dependencies(canon, Some(wide));
                                let images = self.images.as_ref().expect("usable images have a cache");
                                match stats::timed(stats::Timer::ImagePublish, || {
                                    images.publish_world_with_content(
                                        *key,
                                        &delta,
                                        &warnings,
                                        SemanticsIdentity::relocated(),
                                        record.as_ref().map(|r| (source, r)),
                                    )
                                }) {
                                    Ok((identity, content)) => {
                                        let _ = images.publish_latest(&module.name, &keyed, *key);
                                        self.hit = Some(Hit { content, identity });
                                    }
                                    Err(error) => notices.push(CacheNotice {
                                        module: module.name.clone(),
                                        kind: CacheNoticeKind::PublishFailed,
                                        error: error.to_string(),
                                    }),
                                }
                                self.last_world_record = record.map(Arc::new);
                                let state = world.semantic_image();
                                let outcome = ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings,
                                    replayed: true,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices,
                                };
                                return Ok((outcome, Some(delta), Some(state)));
                            }
                            Err(error) => notices.push(CacheNotice {
                                module: module.name.clone(),
                                kind: CacheNoticeKind::RelocationRejected,
                                error: error.to_string(),
                            }),
                        },
                        Relocation::NoCandidate | Relocation::Refused(_) => {}
                    }
                }
                ImageFreshness::Exact if self.audit.is_some() => {
                    audited = Some(self.relocation(wm, merkle, &world, module, source, &dependencies, view, false));
                }
                ImageFreshness::Exact => {}
            }
        }
        // A miss: materialize any header-deferred tactic-only modules before
        // building the tactic world, and recompute `key` / `source` in case any
        // corrupt tactic image was rebuilt with a different interface hash.
        if wide.order.iter().any(|m| self.done[m].deferred) {
            let mat_notices = self.materialize_deferred(elab, &wide.order, hot)?;
            notices.extend(mat_notices);
            self.hit = None;
            self.last_world_record = None;
            let keyed = self.key_dependencies(canon, Some(wide));
            *key = match src_hash {
                Some(hash) => ModuleCacheKey::for_source_hash(&module.name, hash, &keyed, lint_profile),
                None => ModuleCacheKey::for_source(&module.name, &module.src, &keyed, lint_profile),
            };
            source = self.tactic_source_key(module, lint_profile, canon, Some(wide));
        }
        let mut tactic_world =
            stats::timed(stats::Timer::ImageRecheck, || self.world_before(elab, wide)).map_err(placed)?;
        tactic_world.set_lint_profile(lint_profile);
        let wide_dependencies =
            ModuleDependencyIdentity::new(wide.order.iter().map(|m| self.done[m].identity).collect());
        let keyed = self.key_dependencies(canon, Some(wide));
        // Load a previous image built over the exact same `canon + wide`
        // dependencies (so any edit to a tactic module invalidates slice replay)
        // and relocate it from `canon` onto `wide` so unchanged declarations
        // replay without re-running their `by` tactics.
        let prev_in_wide: Option<(ModuleDelta, Option<Arc<WorldRecord>>)> =
            if self.images_usable && (!force_fresh || force.is_some()) {
                let images = self.images.as_ref().expect("usable images have a cache");
                let hot_prev = self
                    .hot_previous
                    .get(&(module.name.clone(), keyed.ordered_interface_hashes().to_vec()))
                    .and_then(|hp| {
                        hp.delta
                            .over_prefix(world.psi().clone())
                            .map(|delta| (delta, hp.world.clone()))
                    });
                let prev_canon = match hot_prev {
                    Some(prev) => Some(prev),
                    None => match stats::timed(stats::Timer::ImageDecode, || {
                        images.load_previous(&module.name, &keyed, world.psi().clone(), self.freshness)
                    }) {
                        Ok(Some(prev)) if self.replayable(&prev) => Some((prev.delta, prev.world.map(Arc::new))),
                        Ok(_) => None,
                        Err(error) => {
                            notices.push(CacheNotice {
                                module: module.name.clone(),
                                kind: CacheNoticeKind::PreviousUnusable,
                                error: error.to_string(),
                            });
                            None
                        }
                    },
                };
                prev_canon.and_then(|(prev, prev_world)| {
                    let to_wide = self.move_map(&canon.order, wide.order.iter().map(String::as_str));
                    let moved = if to_wide.is_identity(tactic_world.psi().bindings.len())
                        && *prev.dependencies() == wide_dependencies
                    {
                        prev.over_prefix(tactic_world.psi().clone())
                    } else {
                        stats::timed(stats::Timer::ImageRelocate, || {
                            prev.relocate(RelocationTarget {
                                dependency_psi: tactic_world.psi().clone(),
                                dependencies: wide_dependencies.clone(),
                                map: &mut |a| to_wide.at(a),
                            })
                        })
                        .ok()
                    };
                    moved.map(|delta| (delta, prev_world))
                })
            } else {
                None
            };
        heather_elab::record_name_lookups();
        let checked: Result<(ModuleDelta, usize, usize, usize), Vec<ElabError>> = if let Some(force_set) = force.clone() {
            if let Some((prev, _)) = &prev_in_wide {
                match tactic_world
                    .check_module_delta_only(&module.name, &module.src, wide_dependencies, prev, force_set)
                {
                    Ok((delta, report, met)) => {
                        self.only_met.extend(met.into_iter().map(|n| format!("{}::{n}", module.name)));
                        Ok((delta, 0, report.replayed, report.forced))
                    }
                    Err(refused) => {
                        self.only_met.extend(refused.met.into_iter().map(|n| format!("{}::{n}", module.name)));
                        Err(refused.errors)
                    }
                }
            } else if self.only_fallback
                && self.images.as_ref().and_then(|imgs| imgs.refusal(&module.name, &keyed)).is_none()
            {
                self.only_met.extend(force_set.iter().map(|n| format!("{}::{n}", module.name)));
                let names: Vec<String> = force_set.iter().map(|n| format!("`{n}`")).collect();
                notices.push(CacheNotice {
                    module: module.name.clone(),
                    kind: CacheNoticeKind::CheckedWhole,
                    error: names.join(", "),
                });
                tactic_world
                    .check_module_delta(&module.name, &module.src, wide_dependencies)
                    .map(|delta| (delta, 0, 0, 0))
            } else {
                let refusal = self.images.as_ref().and_then(|imgs| imgs.refusal(&module.name, &keyed));
                Err(vec![ElabError::Elab {
                    msg: NoPreviousImage { module: module.name.clone(), refusal }.to_string(),
                    span: heather_syntax::Span { start: 0, end: 0 },
                }])
            }
        } else if refusing {
            let (delta, errors, replayed) = match &prev_in_wide {
                Some((prev, _)) => {
                    let (d, e, report) = tactic_world.check_module_delta_refusing_from(
                        &module.name,
                        &module.src,
                        wide_dependencies,
                        prev,
                    );
                    (d, e, report.replayed)
                }
                None => {
                    let (d, e) = tactic_world.check_module_delta_refusing(&module.name, &module.src, wide_dependencies);
                    (d, e, 0)
                }
            };
            if errors.is_empty() {
                Ok((delta, 0, replayed, 0))
            } else {
                let verdict = crate::expect::judge(&module.src, errors.clone());
                if verdict.errors.is_empty() { Ok((delta, verdict.matched, replayed, 0)) } else { Err(errors) }
            }
        } else {
            match &prev_in_wide {
                Some((prev, _)) => tactic_world
                    .check_module_delta_from(&module.name, &module.src, wide_dependencies, prev)
                    .map(|(delta, report)| (delta, 0, report.replayed, 0)),
                None => tactic_world
                    .check_module_delta(&module.name, &module.src, wide_dependencies)
                    .map(|delta| (delta, 0, 0, 0)),
            }
        };
        let looked_up = heather_elab::take_name_lookups().unwrap_or_default();
        let lookups: Option<Vec<String>> = match &prev_in_wide {
            Some((_, prev_world)) => {
                prev_world.as_ref().map(|w| w.lookups.iter().cloned().collect::<BTreeSet<_>>())
            }
            None => Some(BTreeSet::new()),
        }
        .map(|mut ls| {
            ls.extend(looked_up);
            let identifiers = source_identifiers(&module.src);
            ls.into_iter().filter(|l| !identifiers.contains(l)).collect()
        });
        tactic_world.take_omega_reports();
        let warnings = tactic_world.take_warnings();
        let (delta, refusals, replayed_items, forced_items) = match checked {
            Ok(checked) => checked,
            Err(errors) => {
                let outcome = ModuleOutcome {
                    errors,
                    warnings,
                    replayed: false,
                    replayed_items: 0,
                    forced_items: 0,
                    expected_refusals: 0,
                    notices,
                };
                return Ok((outcome, None, None));
            }
        };
        drop(tactic_world);
        self.replayed_items += replayed_items;
        // Moved onto the module's own world: every binding a declaration
        // cites has its place there, or the module is refused.
        let map = self.move_map(&wide.order, canon.order.iter().map(String::as_str));
        let moved = if map.is_identity(world.psi().bindings.len()) && *delta.dependencies() == dependencies {
            delta
                .over_prefix(world.psi().clone())
                .ok_or_else(|| format!("module `{}`'s world has another length", module.name))?
        } else {
            stats::timed(stats::Timer::ImageRelocate, || {
                delta.relocate(RelocationTarget {
                    dependency_psi: world.psi().clone(),
                    dependencies: dependencies.clone(),
                    map: &mut |a| map.at(a),
                })
            })
            .map_err(|e| {
                format!(
                    "module `{}` cites a declaration that only its tactic-only imports reach ({e}): what a \
                     declaration's term names must be in an ordinary import (issues/tactic-only-imports.md)",
                    module.name
                )
            })?
        };
        stats::timed(stats::Timer::ImageRecheck, || world.replay_module_delta(&moved, &dependencies))
            .map_err(|e| placed(format!("replaying it over its own world: {e}")))?;
        if let Some(attempt) = audited {
            self.audit(&module.name, attempt, &moved);
        }
        let record = if let Some((wm, merkle, view)) = world_view_pair.as_mut() {
            let rec = view.as_ref().zip(lookups).and_then(|(v, ls)| {
                stats::timed(stats::Timer::ImageRelocate, || world_record(wm, merkle, start, &moved, v, ls))
            });
            save_world_hashes(&mut self.done, wm, &merkle.slots);
            rec
        } else {
            None
        };
        let publish = force.is_none() || prev_in_wide.is_none();
        if self.images_usable && publish && refusals > 0 {
            let images = self.images.as_ref().expect("usable images have a cache");
            match stats::timed(stats::Timer::ImagePublish, || {
                images.publish_refused(
                    *key,
                    &moved,
                    &warnings,
                    SemanticsIdentity::current(),
                    record.as_ref().map(|r| (source, r)),
                    refusals,
                )
            }) {
                Ok(_) => {
                    let _ = images.publish_latest(&module.name, &keyed, *key);
                }
                Err(error) => {
                    notices.push(CacheNotice { module: module.name.clone(), kind: CacheNoticeKind::PublishFailed, error: error.to_string() });
                }
            }
        } else if self.images_usable && publish {
            let images = self.images.as_ref().expect("usable images have a cache");
            match stats::timed(stats::Timer::ImagePublish, || {
                images.publish_world_with_content(
                    *key,
                    &moved,
                    &warnings,
                    SemanticsIdentity::current(),
                    record.as_ref().map(|r| (source, r)),
                )
            }) {
                Ok((identity, content)) => {
                    let _ = images.publish_latest(&module.name, &keyed, *key);
                    if let Some(gate) = world.gate()
                        && let Some(replay) =
                            self.replay_key_for(&canon.order, &content, moved.opened_dependencies_count())
                    {
                        gate.replay_accepted(&replay);
                    }
                    self.hit = Some(Hit { content, identity });
                }
                Err(error) => notices.push(CacheNotice {
                    module: module.name.clone(),
                    kind: CacheNoticeKind::PublishFailed,
                    error: error.to_string(),
                }),
            }
        }
        self.last_world_record = record.map(Arc::new);
        let outcome = ModuleOutcome {
            errors: Vec::new(),
            warnings,
            replayed: false,
            replayed_items,
            forced_items,
            expected_refusals: refusals,
            notices,
        };
        let state = world.semantic_image();
        Ok((outcome, Some(moved), Some(state)))
    }

    /// Ψ length of the world `order` (after the prelude).
    fn world_len(&self, order: &[String]) -> usize {
        self.base.as_ref().expect("base").len + order.iter().map(|m| self.done[m].len).sum::<usize>()
    }

    /// Decode multiple missing dependency deltas from disk in parallel before
    /// `world_before` replays them, avoiding sequential I/O + SHA-256 + AST
    /// decoding when an edited module falls back past `try_vouched_hit`.
    fn prefetch_deltas(&mut self, canon: &Canon) {
        let Some(images) = self.images.as_ref() else { return };
        let start = if canon.spine > 0 && self.done[&canon.order[canon.spine - 1]].state.is_some() {
            canon.spine
        } else {
            0
        };
        let to_decode: Vec<(String, ModuleCacheKey, usize, usize)> = canon.order[start..]
            .iter()
            .enumerate()
            .filter_map(|(offset, m)| {
                let idx = start + offset;
                let f = &self.done[m];
                if f.delta.is_some() || f.state.is_some() {
                    return None;
                }
                if idx >= canon.spine && f.canon.order[..] != canon.order[..idx] {
                    let new_base = self.world_len(&canon.order[..idx]);
                    let map = self.move_map(&f.canon.order, canon.order[..idx].iter().map(String::as_str));
                    if !map.is_identity(new_base) {
                        let ck = MovedDeltaKey {
                            module: m.clone(),
                            key: f.key,
                            identity: f.identity,
                            content: f.content,
                            new_base,
                            map: map.normalized(),
                        };
                        if self.moved_deltas.contains_key(&ck) {
                            return None;
                        }
                    }
                }
                let wlen = self.world_len(&f.canon.order);
                Some((m.clone(), f.key, wlen, f.source_len))
            })
            .collect();
        if to_decode.len() < 4 {
            return;
        }
        let freshness = self.freshness;
        let max_workers = std::env::var("HEATHER_MODULE_WORKERS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| {
                std::thread::available_parallelism()
                    .map_or(1, |n| n.get())
            })
            .min(4);
        let workers = max_workers.min(to_decode.len());
        if workers < 2 {
            return;
        }
        let next = std::sync::atomic::AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Option<(ModuleDelta, [u8; 32])>>> =
            (0..to_decode.len()).map(|_| std::sync::Mutex::new(None)).collect();
        stats::timed(stats::Timer::ImageDecode, || {
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    let _ = std::thread::Builder::new()
                        .name("delta-prefetch".into())
                        .stack_size(heather_elab::DECODE_THREAD_STACK)
                        .spawn_scoped(scope, || {
                            heather_elab::mark_thread_has_decode_stack();
                            loop {
                                let idx = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                                let Some((_, key, wlen, source_len)) = to_decode.get(idx) else { break };
                                if let Ok(Some(loaded)) =
                                    images.load(*key, placeholder(*wlen), *source_len, freshness)
                                {
                                    *slots[idx].lock().unwrap() = Some((loaded.delta, loaded.content));
                                }
                            }
                        });
                }
            });
        });
        for ((name, _, _, _), slot) in to_decode.into_iter().zip(slots) {
            if let Some((delta, content)) = slot.into_inner().unwrap()
                && let Some(f) = self.done.get_mut(&name)
            {
                f.delta = Some(Arc::new(delta));
                f.content = Some(content);
            }
        }
    }

    /// An elaborator configured as `template` over the canonical world
    /// `canon`: the world of its largest import, extended by the rest
    /// (`docs/infrastructure/module-dag-design.md` §6).
    fn world_before(&mut self, template: &Elaborator, canon: &Canon) -> Result<Elaborator, String> {
        self.prefetch_deltas(canon);
        let image = match canon.spine {
            0 => Arc::clone(&self.base.as_ref().expect("base").image),
            k => self.state_of(template, &canon.order[k - 1].clone())?,
        };
        let mut world = template.fork_over(&image);
        for i in canon.spine..canon.order.len() {
            let order = Arc::clone(&canon.order);
            self.load_into(&mut world, &order[i], &order[..i])?;
            if !self.should_keep_delta(&order[i])
                && let Some(f) = self.done.get_mut(&order[i])
            {
                f.delta = None;
            }
        }
        Ok(world)
    }

    /// The canonical world after `name`, built once.
    fn state_of(&mut self, template: &Elaborator, name: &str) -> Result<Arc<SemanticImage>, String> {
        if let Some(state) = &self.done[name].state {
            return Ok(Arc::clone(state));
        }
        let canon = self.done[name].canon.clone();
        let mut world = self.world_before(template, &canon)?;
        self.load_into(&mut world, name, &canon.order)?;
        let state = Arc::new(world.semantic_image());
        if self.should_keep_state(name) {
            self.done.get_mut(name).expect("finished").state = Some(Arc::clone(&state));
        }
        Ok(state)
    }

    /// `name`'s delta over its canonical world: held, or decoded from the
    /// store against a placeholder prefix of that world's length, or — when
    /// the store no longer has it — elaborated again over that world, made
    /// as `template` is ([`Self::rebuild`]).
    fn canonical_delta(
        &mut self,
        template: &Elaborator,
        name: &str,
    ) -> Result<(Arc<ModuleDelta>, Option<[u8; 32]>), String> {
        let f = &self.done[name];
        if let Some(delta) = &f.delta {
            return Ok((Arc::clone(delta), f.content));
        }
        let images = self.images.as_ref().ok_or("no image store holds it")?;
        let psi = placeholder(self.world_len(&f.canon.order));
        match stats::timed(stats::Timer::ImageDecode, || images.load(f.key, psi, f.source_len, self.freshness)) {
            Ok(Some(loaded)) => {
                let delta = Arc::new(loaded.delta);
                if let Some(f) = self.done.get_mut(name) {
                    f.content = Some(loaded.content);
                    if self.retain_hot {
                        f.delta = Some(Arc::clone(&delta));
                    }
                }
                Ok((delta, Some(loaded.content)))
            }
            Ok(None) => self.rebuild(template, name),
            Err(e) => Err(format!("the image of `{name}` is unusable: {e}")),
        }
    }

    /// Elaborate `name` again over its canonical world, for a session that
    /// planned on its image and found it gone: the store is shared, and
    /// another process's sweep may remove any image it does not pin between
    /// this session's plan and its read (`ModuleImageCache::sweep`,
    /// `issues/image-sweep-removes-planned-image.md`). A miss here is the
    /// ordinary miss the sweep promises, so it costs an elaboration (which
    /// publishes the image again) and not the run.
    ///
    /// The module was checked once already under this key, so it must come
    /// out with the identity its dependents were keyed by; anything else is
    /// reported, never used. The session's own counts and pending hit are
    /// the caller's module's, so they are put back as they were.
    fn rebuild(&mut self, template: &Elaborator, name: &str) -> Result<(Arc<ModuleDelta>, Option<[u8; 32]>), String> {
        let gone = format!("the image of `{name}` is gone from the store");
        let f = &self.done[name];
        let Some((module, lint_profile)) = f.source.clone() else { return Err(gone) };
        let (canon, key, identity) = (f.canon.clone(), f.key, f.identity);
        let dependencies =
            ModuleDependencyIdentity::new(canon.order.iter().map(|m| self.done[m].identity).collect());
        let source = SourceKey::for_source(&module.name, &module.src, lint_profile);
        let mut world = self.world_before(template, &canon).map_err(|why| format!("{gone}, and its world: {why}"))?;
        let counts = (self.hits, self.stale_hits, self.relocated);
        let pending = self.hit.take();
        let (outcome, delta) = self.check_in(&mut world, &module, lint_profile, key, source, dependencies, &canon);
        let hit = std::mem::replace(&mut self.hit, pending);
        (self.hits, self.stale_hits, self.relocated) = counts;
        let Some(delta) = delta else {
            let why = outcome.errors.first().map_or_else(|| "no delta".to_string(), |e| e.to_string());
            return Err(format!("{gone}, and elaborating it again failed: {why}"));
        };
        let rebuilt = hit.as_ref().map_or_else(|| ModuleImageCache::interface_hash(&delta), |hit| hit.identity);
        if rebuilt != identity {
            return Err(format!("{gone}, and elaborating it again gave another interface"));
        }
        Ok((Arc::new(delta), hit.map(|hit| hit.content)))
    }

    const MOVED_DELTA_CACHE_CAP: usize = 256;

    fn cache_moved_delta(&mut self, key: MovedDeltaKey, moved: &ModuleDelta, new_base: usize) {
        if self.moved_deltas.len() >= Self::MOVED_DELTA_CACHE_CAP {
            self.moved_deltas.clear();
        }
        if let Some(stripped) = moved.over_prefix(placeholder(new_base)) {
            self.moved_deltas.insert(key, Arc::new(stripped));
        }
    }

    /// Move `name`'s canonical delta into `world`, whose modules are
    /// `before`, and replay it there (`docs/infrastructure/module-dag-design.md` §4).
    fn load_into(&mut self, world: &mut Elaborator, name: &str, before: &[String]) -> Result<(), String> {
        let (canon_order, key, identity, cached_content, opened) = {
            let f = &self.done[name];
            (Arc::clone(&f.canon.order), f.key, f.identity, f.content, f.opened_deps_count)
        };
        let canonical = canon_order[..] == *before;
        let new_base = world.psi().bindings.len();
        let map = (!canonical).then(|| self.move_map(&canon_order, before.iter().map(String::as_str)));
        let identity_move = canonical || map.as_ref().is_some_and(|m| m.is_identity(new_base));
        let lookup_key = (!identity_move).then(|| MovedDeltaKey {
            module: name.to_string(),
            key,
            identity,
            content: cached_content,
            new_base,
            map: map.as_ref().expect("non-canonical").normalized(),
        });
        let (moved, content, expected_deps) = if let Some(ck) = &lookup_key
            && let Some(cached) = self.moved_deltas.get(ck)
            && let Some(moved) = cached.over_prefix(world.psi().clone())
        {
            self.moved_delta_hits += 1;
            let deps = cached.dependencies().clone();
            (moved, cached_content, deps)
        } else {
            let (delta, content) = self.canonical_delta(world, name)?;
            let deps = delta.dependencies().clone();
            let moved = if identity_move {
                if !canonical {
                    self.moved_delta_hits += 1;
                }
                delta.over_prefix(world.psi().clone()).ok_or_else(|| format!("`{name}`'s world has another length"))?
            } else {
                let map = Arc::new(map.expect("non-canonical"));
                self.composition_relocations += 1;
                let moved = stats::timed(stats::Timer::ImageRelocate, || {
                    let target = RelocationTarget {
                        dependency_psi: world.psi().clone(),
                        dependencies: deps.clone(),
                        map: &mut |a| map.at(a),
                    };
                    if map.is_total() {
                        let lazy = Arc::clone(&map);
                        delta.relocate_lazy_sealed(target, Arc::new(move |a| lazy.at(a)))
                    } else {
                        delta.relocate(target)
                    }
                })
                .map_err(|e| format!("moving `{name}`: {e}"))?;
                let store_key = MovedDeltaKey {
                    module: name.to_string(),
                    key,
                    identity,
                    content,
                    new_base,
                    map: map.normalized(),
                };
                self.cache_moved_delta(store_key, &moved, new_base);
                moved
            };
            (moved, content, deps)
        };
        // A replay is vouched for whole over its own canonical world, and a
        // moved one over the pair of worlds the move is computed from (§13).
        let replay = content.and_then(|c| match canonical {
            true => self.replay_key_for(before, &c, opened),
            false => self.moved_replay_key_for(&canon_order, before.iter().map(String::as_str), &c, opened),
        });
        stats::timed(stats::Timer::ImageRecheck, || {
            world.replay_module_delta_keyed(&moved, &expected_deps, replay.as_ref())
        })
        .map_err(|e| format!("replaying `{name}`: {e}"))?;
        if self.freshness == ImageFreshness::Exact
            && let (Some(gate), Some(rkey)) = (world.gate(), replay.as_ref())
        {
            gate.replay_accepted(rkey);
        }
        Ok(())
    }

    /// The identity of replaying the stored bytes `content` over the world
    /// whose modules are `world`, in order, after the prelude
    /// (`docs/infrastructure/module-dag-design.md` §13): this build (which decodes the bytes
    /// and elaborated the prelude), the prelude's length, and each module of
    /// the world by name and interface hash, which together fix every
    /// binding the bytes' positions name.
    fn replay_key(&self, world: &[String], content: &[u8; 32]) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"heather/module-replay/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(self.base.as_ref().expect("base").len as u64).to_le_bytes());
        self.hash_world(&mut h, world.iter().map(String::as_str));
        h.update(content);
        h.finish()
    }

    /// The identity of replaying the stored bytes `content`, written over
    /// the world `from`, after moving them into the world `to`
    /// (`docs/infrastructure/module-dag-design.md` §13): what [`Self::replay_key`] names,
    /// plus the world the bytes' positions were counted in. The move is a
    /// function of the two worlds' orders and binding counts (§4), so these
    /// fix the moved delta and the world it is replayed over, which is all
    /// the first replay's recheck judged.
    fn moved_replay_key<'a>(
        &self,
        from: &[String],
        to: impl Iterator<Item = &'a str> + ExactSizeIterator,
        content: &[u8; 32],
    ) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"heather/module-replay-moved/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(self.base.as_ref().expect("base").len as u64).to_le_bytes());
        self.hash_world(&mut h, from.iter().map(String::as_str));
        self.hash_world(&mut h, to);
        h.update(content);
        h.finish()
    }

    /// Like [`Self::replay_key`], also binding every dependency's full
    /// semantic content hash (including sealed theorem proofs) for modules
    /// that opened a dependency theorem proof (`opened_deps_count > 0`).
    /// Returns `None` if any dependency has no recorded content hash.
    fn replay_key_with_proofs(&self, world: &[String], content: &[u8; 32]) -> Option<[u8; 32]> {
        let mut h = Sha256::new();
        h.update(b"heather/module-replay-proofs/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(self.base.as_ref().expect("base").len as u64).to_le_bytes());
        h.update(&(world.len() as u64).to_le_bytes());
        for m in world {
            let f = &self.done[m];
            let dep_content = f.content?;
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(&f.identity);
            h.update(&dep_content);
        }
        h.update(content);
        Some(h.finish())
    }

    fn replay_key_for(&self, world: &[String], content: &[u8; 32], opened_deps: usize) -> Option<[u8; 32]> {
        if opened_deps == 0 {
            Some(self.replay_key(world, content))
        } else {
            self.replay_key_with_proofs(world, content)
        }
    }

    /// Like [`Self::moved_replay_key`], also binding every dependency's full
    /// semantic content hash (including sealed theorem proofs) for moved
    /// modules that opened a dependency theorem proof (`opened_deps > 0`).
    fn moved_replay_key_with_proofs<'a>(
        &self,
        from: &[String],
        to: impl Iterator<Item = &'a str> + ExactSizeIterator,
        content: &[u8; 32],
    ) -> Option<[u8; 32]> {
        let mut h = Sha256::new();
        h.update(b"heather/module-replay-moved-proofs/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(self.base.as_ref().expect("base").len as u64).to_le_bytes());
        h.update(&(from.len() as u64).to_le_bytes());
        for m in from {
            let f = &self.done[m];
            let dep_content = f.content?;
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(&f.identity);
            h.update(&dep_content);
        }
        h.update(&(to.len() as u64).to_le_bytes());
        for m in to {
            let f = &self.done[m];
            let dep_content = f.content?;
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(&f.identity);
            h.update(&dep_content);
        }
        h.update(content);
        Some(h.finish())
    }

    fn moved_replay_key_for<'a>(
        &self,
        from: &[String],
        to: impl Iterator<Item = &'a str> + ExactSizeIterator,
        content: &[u8; 32],
        opened_deps: usize,
    ) -> Option<[u8; 32]> {
        if opened_deps == 0 {
            Some(self.moved_replay_key(from, to, content))
        } else {
            self.moved_replay_key_with_proofs(from, to, content)
        }
    }

    /// A world's modules, in order, by name and interface hash.
    fn hash_world<'a>(&self, h: &mut Sha256, world: impl Iterator<Item = &'a str> + ExactSizeIterator) {
        h.update(&(world.len() as u64).to_le_bytes());
        for m in world {
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(&self.done[m].identity);
        }
    }

    /// Move a canonical delta into the caller's world.
    fn into_process(&mut self, elab: &mut Elaborator, name: &str, delta: &ModuleDelta) -> Result<(), String> {
        let (order, key, identity, content) = {
            let f = &self.done[name];
            (Arc::clone(&f.canon.order), f.key, f.identity, f.content)
        };
        let replay = content
            .map(|c| self.moved_replay_key(&order, self.process.iter().map(|(n, _)| n.as_str()), &c));
        let new_base = elab.psi().bindings.len();
        let map = Arc::new(self.move_map(&order, self.process.iter().map(|(n, _)| n.as_str())));
        let moved = if map.is_identity(new_base) {
            self.moved_delta_hits += 1;
            delta.over_prefix(elab.psi().clone()).ok_or_else(|| format!("`{name}`'s world has another length"))?
        } else {
            let cache_key = MovedDeltaKey {
                module: name.to_string(),
                key,
                identity,
                content,
                new_base,
                map: map.normalized(),
            };
            if let Some(cached) = self.moved_deltas.get(&cache_key)
                && let Some(moved) = cached.over_prefix(elab.psi().clone())
            {
                self.moved_delta_hits += 1;
                moved
            } else {
                self.composition_relocations += 1;
                let moved = stats::timed(stats::Timer::ImageRelocate, || {
                    let target = RelocationTarget {
                        dependency_psi: elab.psi().clone(),
                        dependencies: delta.dependencies().clone(),
                        map: &mut |a| map.at(a),
                    };
                    if map.is_total() {
                        let lazy = Arc::clone(&map);
                        delta.relocate_lazy_sealed(target, Arc::new(move |a| lazy.at(a)))
                    } else {
                        delta.relocate(target)
                    }
                })
                .map_err(|e| format!("moving `{name}`: {e}"))?;
                self.cache_moved_delta(cache_key, &moved, new_base);
                moved
            }
        };
        stats::timed(stats::Timer::ImageRecheck, || {
            elab.replay_module_delta_keyed(&moved, delta.dependencies(), replay.as_ref())
        })
        .map_err(|e| format!("replaying `{name}`: {e}"))
    }

    /// The position map from the world `from` to a world whose modules are
    /// `to`, module by module: each module's bindings keep their layout.
    fn move_map<'a>(&self, from: &[String], to: impl Iterator<Item = &'a str>) -> MoveMap {
        let base = self.base.as_ref().expect("base").len;
        let mut at = base;
        let mut new_start = HashMap::new();
        for m in to {
            new_start.insert(m, at);
            at += self.done.get(m).map_or(0, |f| f.len);
        }
        let mut ranges = Vec::with_capacity(from.len());
        let mut at = base;
        for m in from {
            let len = self.done[m].len;
            ranges.push((at, at + len, new_start.get(m.as_str()).copied()));
            at += len;
        }
        MoveMap { base, ranges }
    }

    /// The world under a module checked in the caller's elaborator out of
    /// place, when the store has its image: moved there directly, never
    /// through the canonical world, which only elaboration needs. `None`
    /// sends the module down the canonical path, which reports what this
    /// one saw.
    fn hit_into_process(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        dependencies: &ModuleDependencyIdentity,
        imports: &[String],
        canon: &Canon,
    ) -> Option<ModuleOutcome> {
        let images = self.images.as_ref()?;
        let psi = placeholder(self.world_len(&canon.order));
        let loaded = stats::timed(stats::Timer::ImageDecode, || images.load(key, psi, module.src.len(), self.freshness))
            .ok()??;
        if loaded.delta.dependencies() != dependencies || !self.replayable(&loaded) {
            return None;
        }
        let start = elab.psi().bindings.len();
        let replay = self.moved_replay_key(&canon.order, self.process.iter().map(|(n, _)| n.as_str()), &loaded.content);
        let map = Arc::new(self.move_map(&canon.order, self.process.iter().map(|(n, _)| n.as_str())));
        let moved = if map.is_identity(start) {
            self.moved_delta_hits += 1;
            loaded.delta.over_prefix(elab.psi().clone())?
        } else {
            self.composition_relocations += 1;
            let moved = stats::timed(stats::Timer::ImageRelocate, || {
                let target = RelocationTarget {
                    dependency_psi: elab.psi().clone(),
                    dependencies: dependencies.clone(),
                    map: &mut |a| map.at(a),
                };
                if map.is_total() {
                    let lazy = Arc::clone(&map);
                    loaded.delta.relocate_lazy_sealed(target, Arc::new(move |a| lazy.at(a)))
                } else {
                    loaded.delta.relocate(target)
                }
            })
            .ok()?;
            let cache_key = MovedDeltaKey {
                module: module.name.clone(),
                key,
                identity: loaded.interface_hash,
                content: Some(loaded.content),
                new_base: start,
                map: map.normalized(),
            };
            self.cache_moved_delta(cache_key, &moved, start);
            moved
        };
        stats::timed(stats::Timer::ImageRecheck, || elab.replay_module_delta_keyed(&moved, dependencies, Some(&replay)))
            .ok()?;
        self.hits += 1;
        let mut notices = Vec::new();
        self.note_stale(&module.name, loaded.stale, &mut notices);
        // Keep the canonical delta when the session is retaining hot state or
        // `expect_load` knows a pending module will need it off-spine (so a
        // later `world_before` does not decode it from disk again); `finished_with`
        // drops it as soon as those off-spine users finish.
        let keep_delta = self.retain_hot
            || self
                .load
                .as_ref()
                .is_some_and(|l| l.off_spine_users.get(&module.name).is_some_and(|&n| n > 0));
        let opened_deps_count = loaded.delta.opened_dependencies_count();
        self.done.insert(
            module.name.clone(),
            Finished {
                imports: imports.to_vec(),
                canon: canon.clone(),
                failed: false,
                len: loaded.delta.binding_count(),
                identity: loaded.interface_hash,
                key,
                source_len: module.src.len(),
                registry: Some(Arc::new(loaded.delta.registry_part())),
                digest: OnceLock::new(),
                hashes: None,
                delta: keep_delta.then(|| Arc::new(loaded.delta)),
                content: Some(loaded.content),
                opened_deps_count,
                verified_in_process: false,
                world_record: loaded.world.map(Arc::new),
                warnings: if self.retain_hot { loaded.warnings.clone() } else { Vec::new() },
                expected_refusals: loaded.refusals,
                source: Some((Arc::new(module.clone()), lint_profile)),
                state: None,
                deferred: false,
                deferred_tactics: Vec::new(),
                tactic_keyed: None,
            },
        );
        let end = elab.psi().bindings.len();
        self.process.push((module.name.clone(), start..end));
        Some(ModuleOutcome {
            errors: Vec::new(),
            warnings: loaded.warnings,
            replayed: true,
            replayed_items: 0,
            forced_items: 0,
            expected_refusals: loaded.refusals,
            notices,
        })
    }

    /// Fast in-RAM hit from a resident [`HotCache`]: zero disk I/O, zero `.hmi`
    /// header reads, and zero AST decoding; hydrates `self.done` with any
    /// cached canonical `state`, `delta`, `registry`, `hashes`, and `digest`
    /// so downstream edited modules rebuild their world straight from RAM.
    #[allow(clippy::too_many_arguments)]
    fn try_hot_hit(
        &mut self,
        elab: &Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        imports: &[String],
        canon: &Canon,
        hot: &mut HotCache,
    ) -> Option<ModuleOutcome> {
        self.try_hot_hit_flags(
            elab.review_lints(),
            elab.meaning_check(),
            module,
            lint_profile,
            key,
            imports,
            canon,
            hot,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn try_hot_hit_flags(
        &mut self,
        review_lints: bool,
        meaning_check: bool,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        imports: &[String],
        canon: &Canon,
        hot: &mut HotCache,
    ) -> Option<ModuleOutcome> {
        let hot_key = HotKey {
            key,
            review_lints,
            meaning_check,
            expectations: self.expectations,
        };
        if self.images_usable
            && let Some(entry) = hot.modules.get_mut(&hot_key)
            && let Some((path, expected)) = entry.hmi_stamp.clone()
        {
            let cur = file_stamp(&path);
            if cur != expected {
                // Another reader's LRU `set_modified` touch changes mtime without
                // changing length or content; re-verify the header checksum and
                // content hash before evicting the resident entry.
                let same_len = matches!((expected, cur), (Some((_, a)), Some((_, b))) if a == b);
                let still_valid = same_len
                    && entry.content.is_some()
                    && self.images.as_ref().is_some_and(|imgs| {
                        imgs.peek_vouched(key, module.src.len())
                            .ok()
                            .flatten()
                            .is_some_and(|v| Some(v.content) == entry.content)
                    });
                if still_valid {
                    entry.hmi_stamp = Some((path.clone(), file_stamp(&path)));
                } else {
                    hot.modules.remove(&hot_key);
                    return None;
                }
            }
        }
        let entry = hot.modules.get_mut(&hot_key)?;
        if !self.images_usable && !entry.verified_in_process {
            return None;
        }
        if entry.opened_deps_count > 0 {
            let expected = entry.dep_keys.as_deref()?;
            if expected.len() != canon.order.len()
                || !expected.iter().zip(canon.order.iter()).all(|(k, m)| *k == self.done[m].key)
            {
                return None;
            }
        }
        hot.tick += 1;
        entry.last_used = hot.tick;
        if entry.state.is_some() {
            entry.state_used = hot.tick;
        }
        let digest = OnceLock::new();
        if let Some(d) = entry.digest {
            let _ = digest.set(d);
        }
        let warnings = entry.warnings.clone();
        let expected_refusals = entry.expected_refusals;
        self.hits += 1;
        self.hot_hits += 1;
        self.done.insert(
            module.name.clone(),
            Finished {
                imports: imports.to_vec(),
                canon: canon.clone(),
                failed: false,
                len: entry.len,
                identity: entry.identity,
                key,
                source_len: module.src.len(),
                registry: entry.registry.clone(),
                digest,
                hashes: entry.hashes.clone(),
                delta: entry.delta.clone(),
                content: entry.content,
                opened_deps_count: entry.opened_deps_count,
                verified_in_process: entry.verified_in_process,
                world_record: entry.world_record.clone(),
                warnings: if self.retain_hot { warnings.clone() } else { Vec::new() },
                expected_refusals,
                source: Some((Arc::new(module.clone()), lint_profile)),
                state: entry.state.clone(),
                deferred: false,
                deferred_tactics: Vec::new(),
                tactic_keyed: None,
            },
        );
        Some(ModuleOutcome {
            errors: Vec::new(),
            warnings,
            replayed: true,
            replayed_items: 0,
            forced_items: 0,
            expected_refusals,
            notices: Vec::new(),
        })
    }

    /// Fast whole-module cache hit when no process world is needed: verifies
    /// the artifact header + SHA-256 checksum and asks the gate whether this
    /// exact replay over `canon.order` is already vouched for whole. Skips
    /// `world_before`, AST decoding, relocation, and merkle walking; if a
    /// subsequent module misses the cache and needs this module, `state_of`
    /// and `canonical_delta` load it lazily from the store.
    fn try_vouched_hit(
        &mut self,
        elab: &Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        imports: &[String],
        canon: &Canon,
    ) -> Option<ModuleOutcome> {
        let images = self.images.as_ref()?;
        let gate = elab.gate()?;
        let vouched = stats::timed(stats::Timer::ImageDecode, || {
            images.peek_vouched(key, module.src.len())
        })
        .ok()??;
        if vouched.refusals > 0 && !self.expectations {
            return None;
        }
        let admitted = stats::timed(stats::Timer::ImageRecheck, || {
            let replay = self.replay_key_for(&canon.order, &vouched.content, vouched.opened_deps_count)?;
            gate.admits_replay(&replay).then_some(())
        });
        admitted?;
        self.hits += 1;
        self.done.insert(
            module.name.clone(),
            Finished {
                imports: imports.to_vec(),
                canon: canon.clone(),
                failed: false,
                len: vouched.binding_count,
                identity: vouched.interface_hash,
                key,
                source_len: module.src.len(),
                registry: None,
                digest: OnceLock::new(),
                hashes: None,
                delta: None,
                content: Some(vouched.content),
                opened_deps_count: vouched.opened_deps_count,
                verified_in_process: false,
                world_record: None,
                warnings: if self.retain_hot { vouched.warnings.clone() } else { Vec::new() },
                expected_refusals: vouched.refusals,
                source: Some((Arc::new(module.clone()), lint_profile)),
                state: None,
                deferred: false,
                deferred_tactics: Vec::new(),
                tactic_keyed: None,
            },
        );
        Some(ModuleOutcome {
            errors: Vec::new(),
            warnings: vouched.warnings,
            replayed: true,
            replayed_items: 0,
            forced_items: 0,
            expected_refusals: vouched.refusals,
            notices: Vec::new(),
        })
    }

    fn note_stale(&mut self, module: &str, stale: Option<SemanticsIdentity>, notices: &mut Vec<CacheNotice>) {
        match stale {
            Some(writer) if writer == SemanticsIdentity::relocated() => {
                self.relocated += 1;
                notices.push(CacheNotice {
                    module: module.to_string(),
                    kind: CacheNoticeKind::Relocated,
                    error: "stored after an earlier relocation".into(),
                });
            }
            Some(writer) => {
                self.stale_hits += 1;
                notices.push(CacheNotice {
                    module: module.to_string(),
                    kind: CacheNoticeKind::StaleReplayed,
                    error: format!("build {} rather than {}", writer.short(), SemanticsIdentity::current().short()),
                });
            }
            None => {}
        }
    }

    /// Check or replay `module` in `elab`, whose world is exactly the
    /// canonical world `canon` under it. Returns the module's delta over
    /// that world when it checked.
    #[allow(clippy::too_many_arguments)]
    fn check_in(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        source: SourceKey,
        dependencies: ModuleDependencyIdentity,
        canon: &Canon,
    ) -> (ModuleOutcome, Option<ModuleDelta>) {
        elab.set_lint_profile(lint_profile);
        let start = elab.psi().bindings.len();
        let mut notices = Vec::new();
        self.hit = None;
        self.last_world_record = None;
        if !self.images_usable {
            let shared_key = SharedDeltaKey {
                key,
                review_lints: elab.review_lints(),
                meaning_check: elab.meaning_check(),
            };
            let shared_guard = if self.audit.is_none()
                && self.only.is_empty()
                && let Some(shared) = self.shared_deltas.as_ref()
            {
                match shared.acquire(shared_key) {
                    SharedDeltaSlot::Hit(entry) => {
                        if entry.canon_order == *canon.order
                            && let Some(delta) = entry.delta.over_prefix(elab.psi().clone())
                            && stats::timed(stats::Timer::ImageRecheck, || {
                                elab.replay_module_delta(&delta, &dependencies)
                            })
                            .is_ok()
                        {
                            elab.take_omega_reports();
                            elab.take_warnings();
                            return (
                                ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings: entry.warnings,
                                    replayed: false,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices,
                                },
                                Some(delta),
                            );
                        }
                        None
                    }
                    SharedDeltaSlot::Build(guard) => {
                        if !elab.review_lints()
                            && !elab.meaning_check()
                            && let Some((delta, warnings, lookups, is_stale)) =
                                shared.try_load_fallback(key, elab.psi(), module.src.len(), self.freshness)
                            && stats::timed(stats::Timer::ImageRecheck, || {
                                elab.replay_module_delta(&delta, &dependencies)
                            })
                            .is_ok()
                        {
                            elab.take_omega_reports();
                            elab.take_warnings();
                            if !is_stale {
                                guard.finish(SharedDeltaEntry {
                                    canon_order: canon.order.to_vec(),
                                    delta: Arc::new(delta.clone()),
                                    warnings: warnings.clone(),
                                    lookups,
                                });
                            }
                            return (
                                ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings,
                                    replayed: false,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices,
                                },
                                Some(delta),
                            );
                        }
                        Some(guard)
                    }
                }
            } else {
                None
            };
            let hot_prev = self
                .hot_previous
                .get(&(module.name.clone(), dependencies.ordered_interface_hashes().to_vec()))
                .and_then(|hp| hp.delta.over_prefix(elab.psi().clone()));
            let checked = match &hot_prev {
                Some(prev) => elab
                    .check_module_delta_from(&module.name, &module.src, dependencies, prev)
                    .map(|(delta, report)| (delta, report.replayed)),
                None => elab
                    .check_module_delta(&module.name, &module.src, dependencies)
                    .map(|delta| (delta, 0)),
            };
            elab.take_omega_reports();
            return match checked {
                Ok((delta, replayed_items)) => {
                    self.replayed_items += replayed_items;
                    let warnings = elab.take_warnings();
                    if let Some(guard) = shared_guard {
                        guard.finish(SharedDeltaEntry {
                            canon_order: canon.order.to_vec(),
                            delta: Arc::new(delta.clone()),
                            warnings: warnings.clone(),
                            lookups: None,
                        });
                    }
                    (
                        ModuleOutcome {
                            errors: Vec::new(),
                            warnings,
                            replayed: false,
                            replayed_items,
                            forced_items: 0,
                            expected_refusals: 0,
                            notices,
                        },
                        Some(delta),
                    )
                }
                Err(errors) => (
                    ModuleOutcome { errors, warnings: elab.take_warnings(), replayed: false, replayed_items: 0, forced_items: 0, expected_refusals: 0, notices },
                    None,
                ),
            };
        }
        if let Some(force) = self.only.get(&module.name).cloned() {
            match self.check_only(elab, module, dependencies.clone(), force.clone(), notices) {
                Ok(outcome) => return outcome,
                // No previous image, and the fallback is on: on to the whole
                // check below, which elaborates the named declarations with
                // the rest.
                Err(mut back) => {
                    self.only_met.extend(force.iter().map(|n| format!("{}::{n}", module.name)));
                    let names: Vec<String> = force.iter().map(|n| format!("`{n}`")).collect();
                    back.push(CacheNotice {
                        module: module.name.clone(),
                        kind: CacheNoticeKind::CheckedWhole,
                        error: names.join(", "),
                    });
                    notices = back;
                }
            }
        }
        let images = self.images.as_ref().expect("usable images have a cache");
        // A miss takes the key's build lock and looks again before building:
        // another process missing the same key at the same moment (the suite
        // starts its targets together on an empty or newly stale store) has
        // usually just published it, and replaying beats elaborating twice.
        // Held until this function returns, i.e. past the publication below.
        // A hit never takes it, so concurrent replays stay concurrent.
        let force_fresh = self.force_fresh.contains(&module.name);
        let mut build_lock = None;
        loop {
            // The three phases warm replay is made of — read/checksum/decode,
            // the kernel recheck of the decoded delta, and publication (render
            // plus hash). The fast lane's premise rests on these
            // (`issues/semantic-replay-phase-attribution.md`).
            let decoded = if force_fresh {
                Ok(None)
            } else {
                stats::timed(stats::Timer::ImageDecode, || {
                    images.load(key, elab.psi().clone(), module.src.len(), self.freshness)
                })
            };
            // An image of refusals this session may not stand on is no image.
            let decoded = decoded.map(|loaded| loaded.filter(|l| self.replayable(l)));
            match decoded {
                Ok(Some(loaded)) => {
                    let replay = self.replay_key_for(
                        &canon.order,
                        &loaded.content,
                        loaded.delta.opened_dependencies_count(),
                    );
                    match stats::timed(stats::Timer::ImageRecheck, || {
                        // `elab`'s world is `canon`'s exactly.
                        elab.replay_module_delta_keyed(&loaded.delta, &dependencies, replay.as_ref())
                    }) {
                        Ok(()) => {
                            if let (Some(gate), Some(rkey)) = (elab.gate(), replay.as_ref())
                                && loaded.stale.is_none()
                            {
                                gate.replay_accepted(rkey);
                            }
                            self.hits += 1;
                            self.hit = Some(Hit { content: loaded.content, identity: loaded.interface_hash });
                            self.last_world_record = loaded.world.map(Arc::new);
                            self.note_stale(&module.name, loaded.stale, &mut notices);
                            if loaded.stale.is_none()
                                && loaded.refusals == 0
                                && let Some(shared) = self.shared_deltas.as_ref()
                            {
                                let skey = SharedDeltaKey {
                                    key,
                                    review_lints: elab.review_lints(),
                                    meaning_check: elab.meaning_check(),
                                };
                                if !shared.contains(&skey) {
                                    shared.insert_passive(
                                        skey,
                                        SharedDeltaEntry {
                                            canon_order: canon.order.to_vec(),
                                            delta: Arc::new(loaded.delta.clone()),
                                            warnings: loaded.warnings.clone(),
                                            lookups: self.last_world_record.as_ref().map(|r| r.lookups.clone()),
                                        },
                                    );
                                }
                            }
                            return (
                                ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings: loaded.warnings,
                                    replayed: true,
                                    replayed_items: 0,
                                    forced_items: 0,
                                    expected_refusals: loaded.refusals,
                                    notices,
                                },
                                Some(loaded.delta),
                            );
                        }
                        // A dependency theorem this module computed with has a
                        // new proof under the same statement: an ordinary miss,
                        // which the slice path below turns into re-checking just
                        // the declarations that opened it
                        // (`issues/theorem-witness-unfolding.md`).
                        Err(heather_elab::ModuleReplayError::OpenedProofChanged) => {}
                        Err(error) => notices.push(CacheNotice {
                            module: module.name.clone(),
                            kind: CacheNoticeKind::ReplayRejected,
                            error: error.to_string(),
                        }),
                    }
                }
                Ok(None) if build_lock.is_none() => {
                    if let Some(lock) = images.build_lock(key) {
                        build_lock = Some(lock);
                        continue;
                    }
                }
                Ok(None) => {}
                Err(error) => notices.push(CacheNotice {
                    module: module.name.clone(),
                    kind: CacheNoticeKind::LoadRejected,
                    error: error.to_string(),
                }),
            }
            break;
        }

        if self.expectations && crate::expect::count(&module.src) > 0 {
            return self.check_refusing(elab, module, lint_profile, key, source, dependencies, canon, notices);
        }

        // A miss. What the world under the module offers it, for moving an
        // image of the same source here (the stale lane) or auditing that
        // move against the elaboration (the exact lane), and for the world
        // record the publication below carries either way.
        let (world, mut merkle) = stats::timed(stats::Timer::ImageRelocate, || self.world_view(elab, canon));
        let view = stats::timed(stats::Timer::ImageRelocate, || observe_world(&world, &mut merkle, elab, module));
        if view.is_none() && std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some() {
            eprintln!("relocation-debug {}: no world view", module.name);
        }
        let mut audited = None;
        if !force_fresh && let Some(view) = &view {
            match self.freshness {
                ImageFreshness::AcceptStale => {
                    match stats::timed(stats::Timer::ImageRelocate, || {
                        self.relocation(&world, &mut merkle, elab, module, source, &dependencies, view, false)
                    }) {
                        Relocation::Moved { delta, warnings, lookups } => match stats::timed(stats::Timer::ImageRecheck, || {
                            elab.replay_module_delta(&delta, &dependencies)
                        }) {
                            Ok(()) => {
                                self.hits += 1;
                                self.relocated += 1;
                                notices.push(CacheNotice {
                                    module: module.name.clone(),
                                    kind: CacheNoticeKind::Relocated,
                                    error: "registries and the names it wrote unchanged".into(),
                                });
                                let record = world_record(&world, &mut merkle, start, &delta, view, lookups);
                                save_world_hashes(&mut self.done, &world, &merkle.slots);
                                let images = self.images.as_ref().expect("usable images have a cache");
                                if let Err(error) = stats::timed(stats::Timer::ImagePublish, || {
                                    images.publish_world(
                                        key,
                                        &delta,
                                        &warnings,
                                        SemanticsIdentity::relocated(),
                                        record.as_ref().map(|r| (source, r)),
                                    )
                                }) {
                                    notices.push(CacheNotice {
                                        module: module.name.clone(),
                                        kind: CacheNoticeKind::PublishFailed,
                                        error: error.to_string(),
                                    });
                                }
                                return (
                                    ModuleOutcome {
                                        errors: Vec::new(),
                                        warnings,
                                        replayed: true,
                                        replayed_items: 0,
                                        forced_items: 0,
                                        expected_refusals: 0,
                                        notices,
                                    },
                                    Some(delta),
                                );
                            }
                            Err(error) => notices.push(CacheNotice {
                                module: module.name.clone(),
                                kind: CacheNoticeKind::RelocationRejected,
                                error: error.to_string(),
                            }),
                        },
                        Relocation::NoCandidate => {
                            if std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some() {
                                eprintln!("relocation-debug {}: no candidate", module.name);
                            }
                        }
                        Relocation::Refused(why) => {
                            if std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some() {
                                eprintln!("relocation-debug {}: refused: {why}", module.name);
                            }
                        }
                    }
                }
                ImageFreshness::Exact if self.audit.is_some() => {
                    audited = Some(self.relocation(&world, &mut merkle, elab, module, source, &dependencies, view, false));
                }
                ImageFreshness::Exact => {}
            }
        }
        let images = self.images.as_ref().expect("usable images have a cache");

        let shared_key = SharedDeltaKey {
            key,
            review_lints: elab.review_lints(),
            meaning_check: elab.meaning_check(),
        };
        let shared_guard = if self.audit.is_none()
            && self.only.is_empty()
            && let Some(shared) = self.shared_deltas.as_ref()
        {
            match shared.acquire(shared_key) {
                SharedDeltaSlot::Hit(entry) => {
                    if entry.canon_order == *canon.order
                        && let Some(delta) = entry.delta.over_prefix(elab.psi().clone())
                        && stats::timed(stats::Timer::ImageRecheck, || {
                            elab.replay_module_delta(&delta, &dependencies)
                        })
                        .is_ok()
                    {
                        elab.take_omega_reports();
                        elab.take_warnings();
                        let warnings = entry.warnings;
                        let record = view.zip(entry.lookups).and_then(|(view, lookups)| {
                            stats::timed(stats::Timer::ImageRelocate, || {
                                world_record(&world, &mut merkle, start, &delta, &view, lookups)
                            })
                        });
                        save_world_hashes(&mut self.done, &world, &merkle.slots);
                        match stats::timed(stats::Timer::ImagePublish, || {
                            images.publish_world_with_content(
                                key,
                                &delta,
                                &warnings,
                                SemanticsIdentity::current(),
                                record.as_ref().map(|r| (source, r)),
                            )
                        }) {
                            Ok((identity, content)) => {
                                if let Some(gate) = elab.gate()
                                    && let Some(replay) =
                                        self.replay_key_for(&canon.order, &content, delta.opened_dependencies_count())
                                {
                                    gate.replay_accepted(&replay);
                                }
                                self.hit = Some(Hit { content, identity });
                            }
                            Err(error) => {
                                notices.push(CacheNotice {
                                    module: module.name.clone(),
                                    kind: CacheNoticeKind::PublishFailed,
                                    error: error.to_string(),
                                });
                            }
                        }
                        self.last_world_record = record.map(Arc::new);
                        return (
                            ModuleOutcome {
                                errors: Vec::new(),
                                warnings,
                                replayed: false,
                                replayed_items: 0,
                                forced_items: 0,
                                expected_refusals: 0,
                                notices,
                            },
                            Some(delta),
                        );
                    }
                    None
                }
                SharedDeltaSlot::Build(guard) => {
                    if !elab.review_lints()
                        && !elab.meaning_check()
                        && let Some((delta, warnings, lookups, _)) =
                            shared.try_load_fallback(key, elab.psi(), module.src.len(), ImageFreshness::Exact)
                        && stats::timed(stats::Timer::ImageRecheck, || {
                            elab.replay_module_delta(&delta, &dependencies)
                        })
                        .is_ok()
                    {
                        elab.take_omega_reports();
                        elab.take_warnings();
                        guard.finish(SharedDeltaEntry {
                            canon_order: canon.order.to_vec(),
                            delta: Arc::new(delta.clone()),
                            warnings: warnings.clone(),
                            lookups: lookups.clone(),
                        });
                        let record = view.zip(lookups).and_then(|(view, lookups)| {
                            stats::timed(stats::Timer::ImageRelocate, || {
                                world_record(&world, &mut merkle, start, &delta, &view, lookups)
                            })
                        });
                        save_world_hashes(&mut self.done, &world, &merkle.slots);
                        match stats::timed(stats::Timer::ImagePublish, || {
                            images.publish_world_with_content(
                                key,
                                &delta,
                                &warnings,
                                SemanticsIdentity::current(),
                                record.as_ref().map(|r| (source, r)),
                            )
                        }) {
                            Ok((identity, content)) => {
                                if let Some(gate) = elab.gate()
                                    && let Some(replay) =
                                        self.replay_key_for(&canon.order, &content, delta.opened_dependencies_count())
                                {
                                    gate.replay_accepted(&replay);
                                }
                                self.hit = Some(Hit { content, identity });
                            }
                            Err(error) => {
                                notices.push(CacheNotice {
                                    module: module.name.clone(),
                                    kind: CacheNoticeKind::PublishFailed,
                                    error: error.to_string(),
                                });
                            }
                        }
                        self.last_world_record = record.map(Arc::new);
                        return (
                            ModuleOutcome {
                                errors: Vec::new(),
                                warnings,
                                replayed: false,
                                replayed_items: 0,
                                forced_items: 0,
                                expected_refusals: 0,
                                notices,
                            },
                            Some(delta),
                        );
                    }
                    Some(guard)
                }
            }
        } else {
            None
        };

        // A source miss with a previous image of this module over the same
        // dependencies: the unchanged declarations are reproduced from its
        // slices and the rest elaborated
        // (`docs/infrastructure/declaration-slice-replay-design.md` §4). An unusable
        // previous image is reported and the module elaborated as usual.
        // Its decode is a decode: the previous image is the module's own,
        // often the largest in the closure, and the dashboard reads the
        // column (`issues/semantic-replay-phase-attribution.md`).
        let previous: Option<(ModuleDelta, Option<Arc<WorldRecord>>)> = if force_fresh {
            None
        } else {
            let hot_prev = self
                .hot_previous
                .get(&(module.name.clone(), dependencies.ordered_interface_hashes().to_vec()))
                .and_then(|hp| {
                    hp.delta
                        .over_prefix(elab.psi().clone())
                        .map(|delta| (delta, hp.world.clone()))
                });
            match hot_prev {
                Some(prev) => Some(prev),
                None => match stats::timed(stats::Timer::ImageDecode, || {
                    images.load_previous(&module.name, &dependencies, elab.psi().clone(), self.freshness)
                }) {
                    Ok(previous) => previous.map(|p| (p.delta, p.world.map(Arc::new))),
                    Err(error) => {
                        notices.push(CacheNotice {
                            module: module.name.clone(),
                            kind: CacheNoticeKind::PreviousUnusable,
                            error: error.to_string(),
                        });
                        None
                    }
                },
            }
        };
        // What the elaboration looks up by name beyond what the source
        // spells goes into the world record; declarations reproduced from the
        // previous image looked up what that image's record says they did.
        heather_elab::record_name_lookups();
        let checked = match &previous {
            Some((prev_delta, _)) => elab
                .check_module_delta_from(&module.name, &module.src, dependencies, prev_delta)
                .map(|(delta, report)| (delta, report.replayed)),
            None => elab
                .check_module_delta(&module.name, &module.src, dependencies)
                .map(|delta| (delta, 0)),
        };
        let looked_up = heather_elab::take_name_lookups().unwrap_or_default();
        let lookups = match &previous {
            Some((_, prev_world)) => prev_world.as_ref().map(|w| w.lookups.iter().cloned().collect::<BTreeSet<_>>()),
            None => Some(BTreeSet::new()),
        }
        .map(|mut lookups| {
            lookups.extend(looked_up);
            match &view {
                Some(v) => lookups.into_iter().filter(|l| !v.identifiers.contains(l)).collect::<Vec<_>>(),
                None => {
                    let identifiers = source_identifiers(&module.src);
                    lookups.into_iter().filter(|l| !identifiers.contains(l)).collect::<Vec<_>>()
                }
            }
        });
        let (delta, replayed_items) = match checked {
            Ok(checked) => {
                // Drained, not printed: where an `omega` invocation's time went
                // is the dump's `omega_*` columns now, attributed by
                // declaration rather than by invocation
                // (`docs/infrastructure/instrumentation-design.md` §4). The per-invocation
                // reports stay available through `take_omega_reports`.
                elab.take_omega_reports();
                checked
            }
            Err(errors) => {
                return (
                    ModuleOutcome {
                        errors,
                        warnings: elab.take_warnings(),
                        replayed: false,
                        replayed_items: 0,
                        forced_items: 0,
                        expected_refusals: 0,
                        notices,
                    },
                    None,
                );
            }
        };
        self.replayed_items += replayed_items;
        let warnings = elab.take_warnings();
        if let Some(guard) = shared_guard {
            guard.finish(SharedDeltaEntry {
                canon_order: canon.order.to_vec(),
                delta: Arc::new(delta.clone()),
                warnings: warnings.clone(),
                lookups: lookups.clone(),
            });
        }
        if let Some(audited) = audited {
            self.audit(&module.name, audited, &delta);
        }
        let record = view.zip(lookups).and_then(|(view, lookups)| {
            stats::timed(stats::Timer::ImageRelocate, || world_record(&world, &mut merkle, start, &delta, &view, lookups))
        });
        save_world_hashes(&mut self.done, &world, &merkle.slots);
        let images = self.images.as_ref().expect("usable images have a cache");
        match stats::timed(stats::Timer::ImagePublish, || {
            images.publish_world_with_content(
                key,
                &delta,
                &warnings,
                SemanticsIdentity::current(),
                record.as_ref().map(|r| (source, r)),
            )
        }) {
            Ok((identity, content)) => {
                // Record the whole-replay voucher for both clean modules and
                // modules that opened dependency proofs (keyed by every
                // dependency's content hash in the latter case), and reuse
                // the already-projected identity & content hash on `Finished`.
                if let Some(gate) = elab.gate()
                    && let Some(replay) =
                        self.replay_key_for(&canon.order, &content, delta.opened_dependencies_count())
                {
                    gate.replay_accepted(&replay);
                }
                self.hit = Some(Hit { content, identity });
            }
            Err(error) => {
                notices.push(CacheNotice {
                    module: module.name.clone(),
                    kind: CacheNoticeKind::PublishFailed,
                    error: error.to_string(),
                });
            }
        }
        self.last_world_record = record.map(Arc::new);
        (ModuleOutcome { errors: Vec::new(), warnings, replayed: false, replayed_items, forced_items: 0, expected_refusals: 0, notices }, Some(delta))
    }

    /// A miss of a module with `expect-error` directives, in a session that
    /// judges them (`docs/infrastructure/module-dag-design.md` §11): its errors are judged
    /// here, and it is published with its refusal count when every refusal
    /// is the one its directive names and nothing else failed. A module that
    /// does not meet its directives is an ordinary failure, its raw errors
    /// left for the caller to judge and report.
    ///
    /// A refusal is never carried over from an image: every declaration an
    /// image records as refused is elaborated here. On the stale lanes the
    /// declarations it records as accepted are reproduced from an image of
    /// the same source that moves onto this world, as the early cutoff moves
    /// a module without directives
    /// (`issues/expected-refusal-modules-never-moved.md`); otherwise, and on
    /// the exact lane, the module is elaborated whole.
    #[allow(clippy::too_many_arguments)]
    fn check_refusing(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        lint_profile: LintProfile,
        key: ModuleCacheKey,
        source: SourceKey,
        dependencies: ModuleDependencyIdentity,
        canon: &Canon,
        mut notices: Vec<CacheNotice>,
    ) -> (ModuleOutcome, Option<ModuleDelta>) {
        let start = elab.psi().bindings.len();
        let (world, mut merkle) = stats::timed(stats::Timer::ImageRelocate, || self.world_view(elab, canon));
        let view = stats::timed(stats::Timer::ImageRelocate, || observe_world(&world, &mut merkle, elab, module));
        let debug = std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some();
        if view.is_none() && debug {
            eprintln!("relocation-debug {}: no world view", module.name);
        }
        // The accepted declarations of an image of this source, moved here.
        let mut moved = None;
        let force_fresh = self.force_fresh.contains(&module.name);
        if !force_fresh && let (Some(view), ImageFreshness::AcceptStale) = (&view, self.freshness) {
            match stats::timed(stats::Timer::ImageRelocate, || {
                self.relocation(&world, &mut merkle, elab, module, source, &dependencies, view, true)
            }) {
                Relocation::Moved { delta, warnings, lookups } => match delta.with_warnings(warnings) {
                    Ok(delta) => moved = Some((delta, lookups)),
                    Err(why) => {
                        if debug {
                            eprintln!("relocation-debug {}: refused: {why}", module.name);
                        }
                    }
                },
                Relocation::NoCandidate => {
                    if debug {
                        eprintln!("relocation-debug {}: no candidate", module.name);
                    }
                }
                Relocation::Refused(why) => {
                    if debug {
                        eprintln!("relocation-debug {}: refused: {why}", module.name);
                    }
                }
            }
        }
        // Over moved declarations first, when there are any. A refusal there
        // can read differently from the one a whole elaboration gives: what a
        // refusal says may draw on notes the elaboration of an earlier
        // declaration left in the pass (why a function has no unfolding
        // equation), and a reproduced declaration leaves none. So a module
        // that misses its directives that way is elaborated whole before it
        // is judged to have missed them.
        let mut sliced = None;
        if let Some((previous, _)) = &moved {
            let before = elab.semantic_image();
            heather_elab::record_name_lookups();
            let (delta, errors, report) =
                elab.check_module_delta_refusing_from(&module.name, &module.src, dependencies.clone(), previous);
            let looked_up = heather_elab::take_name_lookups().unwrap_or_default();
            if errors.is_empty() || crate::expect::judge(&module.src, errors.clone()).errors.is_empty() {
                sliced = Some((delta, errors, report.replayed, looked_up));
            } else {
                if debug {
                    eprintln!("relocation-debug {}: its refusals read differently over moved declarations", module.name);
                }
                elab.return_to(&before);
                elab.set_lint_profile(lint_profile);
                moved = None;
            }
        }
        let (delta, errors, replayed_items, looked_up) = match sliced {
            Some(sliced) => sliced,
            None => {
                heather_elab::record_name_lookups();
                let (delta, errors) = elab.check_module_delta_refusing(&module.name, &module.src, dependencies);
                (delta, errors, 0, heather_elab::take_name_lookups().unwrap_or_default())
            }
        };
        elab.take_omega_reports();
        let warnings = elab.take_warnings();
        let refusals = if errors.is_empty() {
            0
        } else {
            let verdict = crate::expect::judge(&module.src, errors.clone());
            if !verdict.errors.is_empty() {
                let outcome = ModuleOutcome {
                    errors,
                    warnings,
                    replayed: false,
                    replayed_items: 0,
                    forced_items: 0,
                    expected_refusals: 0,
                    notices,
                };
                return (outcome, None);
            }
            verdict.matched
        };
        self.replayed_items += replayed_items;
        if replayed_items > 0 {
            self.relocated += 1;
            notices.push(CacheNotice {
                module: module.name.clone(),
                kind: CacheNoticeKind::Relocated,
                error: "registries and the names it wrote unchanged; its refused declarations elaborated again".into(),
            });
        }
        // What the declarations reproduced from the moved image looked up is
        // what that image's record says; the rest was recorded just now.
        let mut lookups: BTreeSet<String> = moved.map(|(_, lookups)| lookups.into_iter().collect()).unwrap_or_default();
        lookups.extend(looked_up);
        let identifiers = source_identifiers(&module.src);
        let lookups: Vec<String> = lookups.into_iter().filter(|l| !identifiers.contains(l)).collect();
        let record = view.and_then(|view| {
            stats::timed(stats::Timer::ImageRelocate, || world_record(&world, &mut merkle, start, &delta, &view, lookups))
        });
        save_world_hashes(&mut self.done, &world, &merkle.slots);
        // An image holding moved declarations is not this build's
        // elaboration of them, and says so: the exact lane does not replay it.
        let semantics = if replayed_items > 0 { SemanticsIdentity::relocated() } else { SemanticsIdentity::current() };
        let images = self.images.as_ref().expect("usable images have a cache");
        if let Err(error) = stats::timed(stats::Timer::ImagePublish, || {
            images.publish_refused(key, &delta, &warnings, semantics, record.as_ref().map(|r| (source, r)), refusals)
        }) {
            notices.push(CacheNotice {
                module: module.name.clone(),
                kind: CacheNoticeKind::PublishFailed,
                error: error.to_string(),
            });
        }
        self.last_world_record = record.map(Arc::new);
        let outcome = ModuleOutcome {
            errors: Vec::new(),
            warnings,
            replayed: false,
            replayed_items,
            forced_items: 0,
            expected_refusals: refusals,
            notices,
        };
        (outcome, Some(delta))
    }

    /// The world under a module whose world is `canon`, as the early cutoff
    /// reads it: its modules with their registry contributions, and a lazily-
    /// materialized content hash per binding. Hashes and digests are
    /// position-independent, so each module's are computed on demand and reused
    /// in every world.
    fn world_view(&mut self, elab: &Elaborator, canon: &Canon) -> (Vec<WorldModule>, WorldMerkle) {
        let psi = elab.psi();
        let base = self.base.as_mut().expect("base");
        let base_len = base.len;
        let base_hashes = match &base.hashes {
            Some(h) => Arc::clone(h),
            None => {
                let mut merkle = Vec::with_capacity(base_len);
                hash_bindings(elab, psi, 0..base_len, &mut merkle);
                let h = Arc::new(merkle);
                base.hashes = Some(Arc::clone(&h));
                h
            }
        };
        let mut slots: Vec<PrefixSlot> = Vec::with_capacity(psi.bindings.len());
        slots.extend(base_hashes.iter().copied().map(PrefixSlot::from_option));
        let mut world = Vec::with_capacity(canon.order.len() + 1);
        let mut module_ranges: HashMap<&str, Range<usize>> = HashMap::with_capacity(canon.order.len());
        if base_len > 0 {
            world.push(WorldModule::new(BASE_MODULE.into(), 0..base_len, None));
        }
        for m in canon.order.iter() {
            let at = slots.len();
            if self.done[m].registry.is_none()
                && let Ok((delta, _)) = self.canonical_delta(elab, m)
            {
                let reg = Arc::new(delta.registry_part());
                if let Some(f) = self.done.get_mut(m) {
                    f.registry = Some(reg);
                }
            }
            let f = self.done.get(m).expect("finished");
            match &f.hashes {
                Some(h) => slots.extend(h.iter().copied()),
                None => slots.resize(at + f.len, PrefixSlot::Uncomputed),
            }
            let range = at..at + f.len;
            module_ranges.insert(m.as_str(), range.clone());
            let wm = WorldModule::new(
                m.clone(),
                range,
                f.registry.clone().or_else(|| Some(Arc::new(RegistryPart::unknown()))),
            );
            if let Some(d) = f.digest.get() {
                let _ = wm.digest.set(*d);
            }
            world.push(wm);
        }
        let mut merkle = WorldMerkle {
            psi: psi.clone(),
            assumptions: elab.assumption_indices(),
            slots,
            digests: DigestMemo::default(),
        };
        // Digests taken here are kept for the next world. A registry part
        // names bindings by where they sit in its module's own canonical
        // world, so its digest is taken over that world's hashes: this
        // world's when the module's world is a prefix of it, and otherwise
        // mapped from the module's canonical order into `merkle` on demand.
        let lead = usize::from(base_len > 0);
        for (i, wm) in world.iter().enumerate() {
            if let Some(f) = self.done.get(&wm.name)
                && f.digest.get().is_none()
                && wm.registry.as_ref().is_some_and(|p| !p.is_inert())
            {
                let own = &f.canon.order;
                let digest = if i == own.len() + lead && own.iter().eq(canon.order[..own.len()].iter()) {
                    wm.registry_digest(&mut merkle)
                } else {
                    let mut own_to_canon: Vec<usize> = (0..base_len).collect();
                    let mut known = true;
                    for m in own.iter().chain(std::iter::once(&wm.name)) {
                        match module_ranges.get(m.as_str()) {
                            Some(r) => own_to_canon.extend(r.clone()),
                            None => {
                                known = false;
                                break;
                            }
                        }
                    }
                    if known {
                        wm.registry_digest_mapped(&mut merkle, &own_to_canon)
                    } else {
                        None
                    }
                };
                let _ = wm.digest.set(digest);
                let _ = f.digest.set(digest);
            }
        }
        save_world_hashes(&mut self.done, &world, &merkle.slots);
        (world, merkle)
    }

    /// Look for an image of this exact source over another world, and move
    /// it onto this one if nothing it observed differs: the world's
    /// registries and what its identifiers resolve to are unchanged, and
    /// every binding it refers to is found again, by content, in the module
    /// it came from (`docs/infrastructure/module-interface-cutoff-design.md` §3). The moved
    /// delta is not replayed here.
    #[allow(clippy::too_many_arguments)]
    fn relocation(
        &self,
        world: &[WorldModule],
        merkle: &mut WorldMerkle,
        elab: &Elaborator,
        module: &Module,
        source: SourceKey,
        dependencies: &ModuleDependencyIdentity,
        view: &WorldView,
        refusing: bool,
    ) -> Relocation {
        let images = self.images.as_ref().expect("usable images have a cache");
        let loaded = match stats::timed(stats::Timer::ImageDecode, || {
            images.load_candidate(source, module.src.len(), self.freshness)
        }) {
            Ok(Some(loaded)) => loaded,
            Ok(None) => return Relocation::NoCandidate,
            Err(error) => return Relocation::Refused(format!("candidate unusable: {error}")),
        };
        // A refusal is the elaborator's verdict: moving it to another world
        // would assert the elaborator refuses there too. A caller that
        // elaborates every refused declaration again (`check_refusing`) asks
        // for the rest of such an image, which moves like any other.
        if loaded.refusals > 0 && !refusing {
            return Relocation::NoCandidate;
        }
        let Some(record) = &loaded.world else {
            return Relocation::NoCandidate;
        };
        if record.registry != view.registry {
            return Relocation::Refused("the world's registries differ".into());
        }
        if Some(record.names) != names_digest(world, merkle, view, &record.lookups) {
            return Relocation::Refused("a name the module wrote resolves differently".into());
        }
        let by_name: HashMap<&str, &WorldModule> = world.iter().map(|m| (m.name.as_str(), m)).collect();
        let mut map = HashMap::with_capacity(record.references.len());
        for r in &record.references {
            let Some(m) = by_name.get(record.modules[r.module as usize].as_str()) else {
                return Relocation::Refused(format!("module `{}` is not in this world", record.modules[r.module as usize]));
            };
            match m.index(merkle).get(&r.hash) {
                Some(same) if same.len() == r.count as usize => {
                    map.insert(r.abs as usize, same[r.rank as usize]);
                }
                _ => {
                    return Relocation::Refused(format!(
                        "a binding of `{}` the module refers to changed",
                        m.name
                    ));
                }
            }
        }
        match loaded.delta.relocate(RelocationTarget {
            dependency_psi: elab.psi().clone(),
            dependencies: dependencies.clone(),
            map: &mut |at| map.get(&at).copied(),
        }) {
            Ok(delta) => Relocation::Moved { delta, warnings: loaded.warnings, lookups: record.lookups.clone() },
            Err(refusal) => Relocation::Refused(refusal.to_string()),
        }
    }

    /// The exact lane's audit: compare what the stale lane would have moved
    /// here with what the elaborator just produced, and append the verdict
    /// (`docs/infrastructure/module-interface-cutoff-design.md` §5). `diverged` names a
    /// module whose relocation the digests let through and whose
    /// interface the elaboration does not reproduce: the cutoff lied.
    fn audit(&self, module: &str, attempt: Relocation, fresh: &ModuleDelta) {
        let (verdict, detail) = match attempt {
            Relocation::NoCandidate => return,
            Relocation::Refused(why) => ("refused", why),
            Relocation::Moved { delta, .. } => {
                if ModuleImageCache::interface_hash(&delta) != ModuleImageCache::interface_hash(fresh) {
                    ("diverged", "interface differs".to_string())
                } else if delta.to_image_bytes() != fresh.to_image_bytes() {
                    if std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some() {
                        if let Some(path) = &self.audit {
                            let _ = std::fs::write(path.with_extension(format!("{module}.moved")), delta.to_image_bytes());
                            let _ = std::fs::write(path.with_extension(format!("{module}.fresh")), fresh.to_image_bytes());
                        }
                    }
                    ("same-interface", "image bytes differ".to_string())
                } else {
                    ("same", String::new())
                }
            }
        };
        let Some(path) = &self.audit else { return };
        let line = format!("{module}\t{verdict}\t{detail}\n");
        if let Ok(mut file) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
            let _ = file.write_all(line.as_bytes());
        }
    }

    /// The `--only` path for a module with named declarations: the module's
    /// previous image over the current dependency world is the prefix, the
    /// named items elaborate from source, and nothing is published
    /// (`docs/infrastructure/check-only-design.md` §2). The source-keyed image is not
    /// consulted — a hit would replay the whole module and elaborate nothing.
    fn check_only(
        &mut self,
        elab: &mut Elaborator,
        module: &Module,
        dependencies: ModuleDependencyIdentity,
        force: BTreeSet<String>,
        mut notices: Vec<CacheNotice>,
    ) -> Result<(ModuleOutcome, Option<ModuleDelta>), Vec<CacheNotice>> {
        let images = self.images.as_ref().expect("usable images have a cache");
        let hot_prev = self
            .hot_previous
            .get(&(module.name.clone(), dependencies.ordered_interface_hashes().to_vec()))
            .and_then(|hp| hp.delta.over_prefix(elab.psi().clone()));
        let refused = |notices: Vec<CacheNotice>| {
            (
                ModuleOutcome {
                    errors: vec![ElabError::Elab {
                        msg: NoPreviousImage {
                            module: module.name.clone(),
                            refusal: images.refusal(&module.name, &dependencies),
                        }
                        .to_string(),
                        span: heather_syntax::Span { start: 0, end: 0 },
                    }],
                    warnings: Vec::new(),
                    replayed: false,
                    replayed_items: 0,
                    forced_items: 0,
                    expected_refusals: 0,
                    notices,
                },
                None,
            )
        };
        let previous = match hot_prev {
            Some(delta) => delta,
            None => match stats::timed(stats::Timer::ImageDecode, || {
                images.load_previous(&module.name, &dependencies, elab.psi().clone(), self.freshness)
            }) {
                Ok(Some(previous)) => previous.delta,
                // A store that refused the image on size would refuse it
                // again after a whole check: that one stays a refusal.
                Ok(None) if self.only_fallback && images.refusal(&module.name, &dependencies).is_none() => {
                    return Err(notices);
                }
                Ok(None) => return Ok(refused(notices)),
                Err(error) => {
                    notices.push(CacheNotice {
                        module: module.name.clone(),
                        kind: CacheNoticeKind::PreviousUnusable,
                        error: error.to_string(),
                    });
                    if self.only_fallback {
                        return Err(notices);
                    }
                    return Ok(refused(notices));
                }
            },
        };
        Ok(match elab.check_module_delta_only(&module.name, &module.src, dependencies, &previous, force) {
            Ok((delta, report, met)) => {
                elab.take_omega_reports();
                self.replayed_items += report.replayed;
                self.only_met.extend(met.into_iter().map(|n| format!("{}::{n}", module.name)));
                // The delta a full check would have published, so later
                // modules are checked over the same world; the image itself
                // is not written.
                (
                    ModuleOutcome {
                        errors: Vec::new(),
                        warnings: elab.take_warnings(),
                        replayed: false,
                        replayed_items: report.replayed,
                        forced_items: report.forced,
                        expected_refusals: 0,
                        notices,
                    },
                    Some(delta),
                )
            }
            Err(refused) => {
                self.only_met.extend(refused.met.into_iter().map(|n| format!("{}::{n}", module.name)));
                (
                    ModuleOutcome {
                        errors: refused.errors,
                        warnings: elab.take_warnings(),
                        replayed: false,
                        replayed_items: 0,
                        forced_items: 0,
                        expected_refusals: 0,
                        notices,
                    },
                    None,
                )
            }
        })
    }
}

impl Finished {
    fn failed(imports: Vec<String>, canon: Canon, source_len: usize) -> Self {
        Finished {
            imports,
            canon,
            failed: true,
            len: 0,
            identity: [0; 32],
            key: ModuleCacheKey::for_source("", "", &ModuleDependencyIdentity::default(), LintProfile::Default),
            source_len,
            registry: None,
            digest: OnceLock::new(),
            hashes: None,
            delta: None,
            content: None,
            opened_deps_count: 0,
            verified_in_process: false,
            world_record: None,
            warnings: Vec::new(),
            expected_refusals: 0,
            source: None,
            state: None,
            deferred: false,
            deferred_tactics: Vec::new(),
            tactic_keyed: None,
        }
    }
}

/// [`SemanticSession::move_map`]'s map: old position to new.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MoveMap {
    base: usize,
    /// Per module of the old world, in order: its old range and its new
    /// start, `None` when the new world does not hold it.
    ranges: Vec<(usize, usize, Option<usize>)>,
}

impl MoveMap {
    fn at(&self, a: usize) -> Option<usize> {
        if a < self.base {
            return Some(a);
        }
        let i = self.ranges.partition_point(|&(_, end, _)| end <= a);
        let &(start, end, new) = self.ranges.get(i)?;
        (start..end).contains(&a).then_some(new? + (a - start))
    }

    fn is_total(&self) -> bool {
        self.ranges.iter().all(|&(start, end, new)| start == end || new.is_some())
    }

    fn old_base(&self) -> usize {
        self.ranges.last().map_or(self.base, |&(_, end, _)| end)
    }

    /// True when every binding position below `old_base` maps to itself and the
    /// target prefix has the same length (`new_base == old_base`), so own
    /// bindings also keep their positions and `ModuleDelta::over_prefix` is an
    /// exact, zero-relocation identity.
    fn is_identity(&self, new_base: usize) -> bool {
        new_base == self.old_base()
            && self.ranges.iter().all(|&(start, end, new)| start == end || new == Some(start))
    }

    /// Drop empty (`start == end`) ranges, which `at` never matches, so moves
    /// differing only in 0-binding modules share one cache key.
    fn normalized(&self) -> MoveMap {
        MoveMap {
            base: self.base,
            ranges: self.ranges.iter().copied().filter(|&(s, e, _)| s < e).collect(),
        }
    }
}

/// Key for [`SemanticSession::moved_deltas`]: uniquely identifies a relocated
/// `ModuleDelta` (up to `dependency_psi`, swapped in via `over_prefix`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MovedDeltaKey {
    module: String,
    key: ModuleCacheKey,
    identity: [u8; 32],
    content: Option<[u8; 32]>,
    new_base: usize,
    map: MoveMap,
}

/// A prefix of `len` bindings that are nobody: what an image is decoded
/// against when it is moved before it is replayed. Its length is all the
/// decoder reads of it, and the move replaces it before the replay compares
/// the prefix with the world's.
fn placeholder(len: usize) -> GlobalCtx {
    GlobalCtx::new(vec![GlobalBinding::Ctx; len])
}

/// Outcome of [`SemanticSession::prepare_parallel`].
pub enum ParallelPlan {
    /// Already decided on the main thread (vouched hit or blocked by failed import).
    Done(ModuleOutcome),
    /// Self-contained work unit ready to execute on any worker thread.
    Spawn(Box<PreparedModule>),
    /// Mode requires running on the main session path (`check_with_imports`).
    Serial,
}

/// Extra world state carried by [`PreparedModule`] when a module has
/// tactic-only imports (`import … for tactics;`): the worker elaborates over
/// `wide_image` and relocates the resulting delta back onto `canon` before
/// replaying and publishing.
struct PreparedTacticWorld {
    wide_image: SemanticImage,
    wide_dependencies: ModuleDependencyIdentity,
    keyed: ModuleDependencyIdentity,
    canon_to_wide: MoveMap,
    wide_to_canon: MoveMap,
}

/// Self-contained, `Send` unit of work for checking one module over its
/// canonical import world (and optional tactic world) on a worker thread.
pub struct PreparedModule {
    pub index: usize,
    module: Module,
    lint_profile: LintProfile,
    review_lints: bool,
    meaning_check: bool,
    force_fresh: bool,
    kernel_workers: usize,
    theorem_workers: usize,
    gate: Option<Arc<dyn heather_elab::gate::KernelGate>>,
    expectations: bool,
    imports: Vec<String>,
    canon_order: Vec<String>,
    canon_spine: usize,
    canon_deps: Vec<(String, [u8; 32], Option<[u8; 32]>)>,
    base_len: usize,
    dependencies: ModuleDependencyIdentity,
    key: ModuleCacheKey,
    source: Option<SourceKey>,
    start: usize,
    image: SemanticImage,
    images: Option<ModuleImageCache>,
    world_view: Option<(Vec<WorldModule>, WorldMerkle)>,
    hot_previous: Option<HotPrevious>,
    shared_deltas: Option<Arc<SharedDeltaCache>>,
    tactic: Option<PreparedTacticWorld>,
    pre_notices: Vec<CacheNotice>,
}

/// Result returned from a worker thread to [`SemanticSession::commit_parallel`].
pub struct CompletedModule {
    pub index: usize,
    module: Module,
    lint_profile: LintProfile,
    imports: Vec<String>,
    canon_order: Vec<String>,
    canon_spine: usize,
    key: ModuleCacheKey,
    outcome: ModuleOutcome,
    delta: Option<ModuleDelta>,
    state: Option<SemanticImage>,
    hit: Option<Hit>,
    world_record: Option<WorldRecord>,
    was_hit: bool,
    replayed_items: usize,
    tactic_keyed: Option<Vec<[u8; 32]>>,
    stats: stats::ThreadStats,
}

const _: fn() = || {
    fn assert_send<T: Send>() {}
    assert_send::<PreparedModule>();
    assert_send::<CompletedModule>();
};

fn replay_key_for_deps(
    base_len: usize,
    deps: &[(String, [u8; 32], Option<[u8; 32]>)],
    content: &[u8; 32],
    opened_deps: usize,
) -> Option<[u8; 32]> {
    let mut h = Sha256::new();
    if opened_deps == 0 {
        h.update(b"heather/module-replay/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(base_len as u64).to_le_bytes());
        h.update(&(deps.len() as u64).to_le_bytes());
        for (m, identity, _) in deps {
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(identity);
        }
        h.update(content);
        Some(h.finish())
    } else {
        h.update(b"heather/module-replay-proofs/1\0");
        h.update(&SemanticsIdentity::current().bytes());
        h.update(&(base_len as u64).to_le_bytes());
        h.update(&(deps.len() as u64).to_le_bytes());
        for (m, identity, dep_content) in deps {
            let dep_content = (*dep_content)?;
            h.update(&(m.len() as u64).to_le_bytes());
            h.update(m.as_bytes());
            h.update(identity);
            h.update(&dep_content);
        }
        h.update(content);
        Some(h.finish())
    }
}

impl PreparedModule {
    /// Override the Stage 3 leaf theorem worker count for this module worker
    /// (used by module-level schedulers to divide the theorem-worker budget
    /// across concurrent modules in the current wave).
    pub fn with_theorem_workers(mut self, workers: usize) -> Self {
        self.theorem_workers = workers.max(1);
        self
    }

    /// Elaborate `self.module` either directly in `elab` (`canon`) or over
    /// `self.tactic`'s wider world followed by relocation + replay onto `elab`.
    #[allow(clippy::type_complexity)]
    fn elaborate_in(
        &self,
        elab: &mut Elaborator,
        previous: Option<&ModuleDelta>,
    ) -> Result<(ModuleDelta, Vec<Warning>, usize), (Vec<ElabError>, Vec<Warning>)> {
        let Some(tactic) = &self.tactic else {
            let checked = match previous {
                Some(prev_delta) => elab
                    .check_module_delta_from(
                        &self.module.name,
                        &self.module.src,
                        self.dependencies.clone(),
                        prev_delta,
                    )
                    .map(|(delta, report)| (delta, report.replayed)),
                None => elab
                    .check_module_delta(&self.module.name, &self.module.src, self.dependencies.clone())
                    .map(|delta| (delta, 0)),
            };
            elab.take_omega_reports();
            let warnings = elab.take_warnings();
            return match checked {
                Ok((delta, replayed)) => Ok((delta, warnings, replayed)),
                Err(errors) => Err((errors, warnings)),
            };
        };
        let mut tactic_elab = tactic.wide_image.elaborator();
        tactic_elab.set_review_lints(self.review_lints);
        tactic_elab.set_meaning_check(self.meaning_check);
        tactic_elab.set_kernel_workers(self.kernel_workers);
        tactic_elab.set_theorem_workers(self.theorem_workers);
        tactic_elab.set_lint_profile(self.lint_profile);
        if let Some(g) = &self.gate {
            tactic_elab.set_gate(g.fork_for_worker().unwrap_or_else(|| Arc::clone(g)));
        }
        let prev_in_wide = previous.and_then(|prev| {
            if tactic.canon_to_wide.is_identity(tactic_elab.psi().bindings.len())
                && *prev.dependencies() == tactic.wide_dependencies
            {
                prev.over_prefix(tactic_elab.psi().clone())
            } else {
                stats::timed(stats::Timer::ImageRelocate, || {
                    prev.relocate(RelocationTarget {
                        dependency_psi: tactic_elab.psi().clone(),
                        dependencies: tactic.wide_dependencies.clone(),
                        map: &mut |a| tactic.canon_to_wide.at(a),
                    })
                })
                .ok()
            }
        });
        let checked = match &prev_in_wide {
            Some(prev_delta) => tactic_elab
                .check_module_delta_from(
                    &self.module.name,
                    &self.module.src,
                    tactic.wide_dependencies.clone(),
                    prev_delta,
                )
                .map(|(delta, report)| (delta, report.replayed)),
            None => tactic_elab
                .check_module_delta(&self.module.name, &self.module.src, tactic.wide_dependencies.clone())
                .map(|delta| (delta, 0)),
        };
        tactic_elab.take_omega_reports();
        let warnings = tactic_elab.take_warnings();
        drop(tactic_elab);
        let (delta, replayed) = match checked {
            Ok(ok) => ok,
            Err(errors) => return Err((errors, warnings)),
        };
        let moved = if tactic.wide_to_canon.is_identity(elab.psi().bindings.len())
            && *delta.dependencies() == self.dependencies
        {
            delta.over_prefix(elab.psi().clone()).ok_or_else(|| {
                (
                    vec![ElabError::Elab {
                        msg: format!("module `{}`'s world has another length", self.module.name),
                        span: heather_syntax::Span { start: 0, end: 0 },
                    }],
                    warnings.clone(),
                )
            })?
        } else {
            stats::timed(stats::Timer::ImageRelocate, || {
                delta.relocate(RelocationTarget {
                    dependency_psi: elab.psi().clone(),
                    dependencies: self.dependencies.clone(),
                    map: &mut |a| tactic.wide_to_canon.at(a),
                })
            })
            .map_err(|e| {
                (
                    vec![ElabError::Elab {
                        msg: format!(
                            "module `{}` cites a declaration that only its tactic-only imports reach ({e}): what a \
                             declaration's term names must be in an ordinary import (issues/tactic-only-imports.md)",
                            self.module.name
                        ),
                        span: heather_syntax::Span { start: 0, end: 0 },
                    }],
                    warnings.clone(),
                )
            })?
        };
        stats::timed(stats::Timer::ImageRecheck, || {
            elab.replay_module_delta(&moved, &self.dependencies)
        })
        .map_err(|e| {
            (
                vec![ElabError::Elab {
                    msg: format!(
                        "module `{}` could not be placed in its world: replaying it over its own world: {e}",
                        self.module.name
                    ),
                    span: heather_syntax::Span { start: 0, end: 0 },
                }],
                warnings.clone(),
            )
        })?;
        Ok((moved, warnings, replayed))
    }

    /// Execute this module check on the current (worker) thread.
    pub fn execute(mut self, collect_timings: bool) -> CompletedModule {
        let mark = stats::collect_worker_start(collect_timings);
        let tactic_keyed = self
            .tactic
            .as_ref()
            .map(|t| t.keyed.ordered_interface_hashes().to_vec());
        let (outcome, delta, state, hit, world_record, was_hit, replayed_items) = {
            let _module = stats::scope(stats::ScopeKind::Module, &self.module.name, "");
            let mut elab = self.image.elaborator();
            elab.set_review_lints(self.review_lints);
            elab.set_meaning_check(self.meaning_check);
            elab.set_kernel_workers(self.kernel_workers);
            elab.set_theorem_workers(self.theorem_workers);
            elab.set_lint_profile(self.lint_profile);
            if let Some(g) = &self.gate {
                elab.set_gate(g.fork_for_worker().unwrap_or_else(|| Arc::clone(g)));
            }
            let mut notices = std::mem::take(&mut self.pre_notices);
            if let Some(images) = &self.images {
                let mut build_lock = None;
                let mut replayed_result = None;
                loop {
                    let decoded = if self.force_fresh {
                        Ok(None)
                    } else {
                        stats::timed(stats::Timer::ImageDecode, || {
                            images.load(self.key, elab.psi().clone(), self.module.src.len(), ImageFreshness::Exact)
                        })
                    };
                    let decoded = decoded.map(|loaded| {
                        loaded.filter(|l| l.refusals == 0 || (self.expectations && l.stale.is_none()))
                    });
                    match decoded {
                        Ok(Some(loaded)) => {
                            let replay = replay_key_for_deps(
                                self.base_len,
                                &self.canon_deps,
                                &loaded.content,
                                loaded.delta.opened_dependencies_count(),
                            );
                            match stats::timed(stats::Timer::ImageRecheck, || {
                                elab.replay_module_delta_keyed(&loaded.delta, &self.dependencies, replay.as_ref())
                            }) {
                                Ok(()) => {
                                    if let (Some(gate), Some(rkey)) = (elab.gate(), replay.as_ref())
                                        && loaded.stale.is_none()
                                    {
                                        gate.replay_accepted(rkey);
                                    }
                                    if loaded.stale.is_none()
                                        && loaded.refusals == 0
                                        && let Some(shared) = self.shared_deltas.as_ref()
                                    {
                                        let skey = SharedDeltaKey {
                                            key: self.key,
                                            review_lints: self.review_lints,
                                            meaning_check: self.meaning_check,
                                        };
                                        if !shared.contains(&skey) {
                                            shared.insert_passive(
                                                skey,
                                                SharedDeltaEntry {
                                                    canon_order: self.canon_order.clone(),
                                                    delta: Arc::new(loaded.delta.clone()),
                                                    warnings: loaded.warnings.clone(),
                                                    lookups: loaded.world.as_ref().map(|r| r.lookups.clone()),
                                                },
                                            );
                                        }
                                    }
                                    let state = Some(elab.semantic_image());
                                    replayed_result = Some((
                                        ModuleOutcome {
                                            errors: Vec::new(),
                                            warnings: loaded.warnings,
                                            replayed: true,
                                            replayed_items: 0,
                                            forced_items: 0,
                                            expected_refusals: loaded.refusals,
                                            notices: std::mem::take(&mut notices),
                                        },
                                        Some(loaded.delta),
                                        state,
                                        Some(Hit { content: loaded.content, identity: loaded.interface_hash }),
                                        loaded.world,
                                        true,
                                        0,
                                    ));
                                    break;
                                }
                                Err(heather_elab::ModuleReplayError::OpenedProofChanged) => {}
                                Err(error) => notices.push(CacheNotice {
                                    module: self.module.name.clone(),
                                    kind: CacheNoticeKind::ReplayRejected,
                                    error: error.to_string(),
                                }),
                            }
                        }
                        Ok(None) if build_lock.is_none() => {
                            if let Some(lock) = images.build_lock(self.key) {
                                build_lock = Some(lock);
                                continue;
                            }
                        }
                        Ok(None) => {}
                        Err(error) => notices.push(CacheNotice {
                            module: self.module.name.clone(),
                            kind: CacheNoticeKind::LoadRejected,
                            error: error.to_string(),
                        }),
                    }
                    break;
                }
                if let Some(res) = replayed_result {
                    res
                } else {
                    let view = self.world_view.as_mut().and_then(|(w, m)| {
                        stats::timed(stats::Timer::ImageRelocate, || observe_world(w, m, &elab, &self.module))
                    });
                    let shared_key = SharedDeltaKey {
                        key: self.key,
                        review_lints: self.review_lints,
                        meaning_check: self.meaning_check,
                    };
                    let mut shared_reused = None;
                    let shared_guard = if let Some(shared) = self.shared_deltas.as_ref() {
                        match shared.acquire(shared_key) {
                            SharedDeltaSlot::Hit(entry) => {
                                if entry.canon_order == self.canon_order
                                    && let Some(delta) = entry.delta.over_prefix(elab.psi().clone())
                                    && stats::timed(stats::Timer::ImageRecheck, || {
                                        elab.replay_module_delta(&delta, &self.dependencies)
                                    })
                                    .is_ok()
                                {
                                    elab.take_omega_reports();
                                    elab.take_warnings();
                                    let warnings = entry.warnings;
                                    let state = Some(elab.semantic_image());
                                    let record = self.world_view.as_mut().zip(view.as_ref().zip(entry.lookups)).and_then(
                                        |((w, m), (view, lookups))| {
                                            stats::timed(stats::Timer::ImageRelocate, || {
                                                world_record(w, m, self.start, &delta, view, lookups)
                                            })
                                        },
                                    );
                                    let source = self.source.expect("source key for cacheable module");
                                    let hit = match stats::timed(stats::Timer::ImagePublish, || {
                                        images.publish_world_with_content(
                                            self.key,
                                            &delta,
                                            &warnings,
                                            SemanticsIdentity::current(),
                                            record.as_ref().map(|r| (source, r)),
                                        )
                                    }) {
                                        Ok((identity, content)) => {
                                            if let Some(tactic) = &self.tactic {
                                                let _ = images.publish_latest(&self.module.name, &tactic.keyed, self.key);
                                            }
                                            if let Some(gate) = elab.gate()
                                                && let Some(replay) = replay_key_for_deps(
                                                    self.base_len,
                                                    &self.canon_deps,
                                                    &content,
                                                    delta.opened_dependencies_count(),
                                                )
                                            {
                                                gate.replay_accepted(&replay);
                                            }
                                            Some(Hit { content, identity })
                                        }
                                        Err(error) => {
                                            notices.push(CacheNotice {
                                                module: self.module.name.clone(),
                                                kind: CacheNoticeKind::PublishFailed,
                                                error: error.to_string(),
                                            });
                                            None
                                        }
                                    };
                                    shared_reused = Some((
                                        ModuleOutcome {
                                            errors: Vec::new(),
                                            warnings,
                                            replayed: false,
                                            replayed_items: 0,
                                            forced_items: 0,
                                            expected_refusals: 0,
                                            notices: std::mem::take(&mut notices),
                                        },
                                        Some(delta),
                                        state,
                                        hit,
                                        record,
                                        false,
                                        0,
                                    ));
                                }
                                None
                            }
                            SharedDeltaSlot::Build(guard) => {
                                if !self.review_lints
                                    && !self.meaning_check
                                    && let Some((delta, warnings, lookups, _)) =
                                        shared.try_load_fallback(self.key, elab.psi(), self.module.src.len(), ImageFreshness::Exact)
                                    && stats::timed(stats::Timer::ImageRecheck, || {
                                        elab.replay_module_delta(&delta, &self.dependencies)
                                    })
                                    .is_ok()
                                {
                                    elab.take_omega_reports();
                                    elab.take_warnings();
                                    guard.finish(SharedDeltaEntry {
                                        canon_order: self.canon_order.clone(),
                                        delta: Arc::new(delta.clone()),
                                        warnings: warnings.clone(),
                                        lookups: lookups.clone(),
                                    });
                                    let state = Some(elab.semantic_image());
                                    let record = self.world_view.as_mut().zip(view.as_ref().zip(lookups)).and_then(
                                        |((w, m), (view, lookups))| {
                                            stats::timed(stats::Timer::ImageRelocate, || {
                                                world_record(w, m, self.start, &delta, view, lookups)
                                            })
                                        },
                                    );
                                    let source = self.source.expect("source key for cacheable module");
                                    let hit = match stats::timed(stats::Timer::ImagePublish, || {
                                        images.publish_world_with_content(
                                            self.key,
                                            &delta,
                                            &warnings,
                                            SemanticsIdentity::current(),
                                            record.as_ref().map(|r| (source, r)),
                                        )
                                    }) {
                                        Ok((identity, content)) => {
                                            if let Some(tactic) = &self.tactic {
                                                let _ = images.publish_latest(&self.module.name, &tactic.keyed, self.key);
                                            }
                                            if let Some(gate) = elab.gate()
                                                && let Some(replay) = replay_key_for_deps(
                                                    self.base_len,
                                                    &self.canon_deps,
                                                    &content,
                                                    delta.opened_dependencies_count(),
                                                )
                                            {
                                                gate.replay_accepted(&replay);
                                            }
                                            Some(Hit { content, identity })
                                        }
                                        Err(error) => {
                                            notices.push(CacheNotice {
                                                module: self.module.name.clone(),
                                                kind: CacheNoticeKind::PublishFailed,
                                                error: error.to_string(),
                                            });
                                            None
                                        }
                                    };
                                    shared_reused = Some((
                                        ModuleOutcome {
                                            errors: Vec::new(),
                                            warnings,
                                            replayed: false,
                                            replayed_items: 0,
                                            forced_items: 0,
                                            expected_refusals: 0,
                                            notices: std::mem::take(&mut notices),
                                        },
                                        Some(delta),
                                        state,
                                        hit,
                                        record,
                                        false,
                                        0,
                                    ));
                                    None
                                } else {
                                    Some(guard)
                                }
                            }
                        }
                    } else {
                        None
                    };
                    if let Some(res) = shared_reused {
                        res
                    } else {
                    let prev_deps = self.tactic.as_ref().map_or(&self.dependencies, |t| &t.keyed);
                    let previous: Option<(ModuleDelta, Option<Arc<WorldRecord>>)> = if self.force_fresh {
                        None
                    } else {
                        let hot_prev = self.hot_previous.as_ref().and_then(|hp| {
                            hp.delta
                                .over_prefix(elab.psi().clone())
                                .map(|delta| (delta, hp.world.clone()))
                        });
                        match hot_prev {
                            Some(prev) => Some(prev),
                            None => match stats::timed(stats::Timer::ImageDecode, || {
                                images.load_previous(
                                    &self.module.name,
                                    prev_deps,
                                    elab.psi().clone(),
                                    ImageFreshness::Exact,
                                )
                            }) {
                                Ok(previous) => previous.map(|p| (p.delta, p.world.map(Arc::new))),
                                Err(error) => {
                                    notices.push(CacheNotice {
                                        module: self.module.name.clone(),
                                        kind: CacheNoticeKind::PreviousUnusable,
                                        error: error.to_string(),
                                    });
                                    None
                                }
                            },
                        }
                    };
                    heather_elab::record_name_lookups();
                    let checked = self.elaborate_in(&mut elab, previous.as_ref().map(|(d, _)| d));
                    let looked_up = heather_elab::take_name_lookups().unwrap_or_default();
                    let lookups = match &previous {
                        Some((_, prev_world)) => {
                            prev_world.as_ref().map(|w| w.lookups.iter().cloned().collect::<BTreeSet<_>>())
                        }
                        None => Some(BTreeSet::new()),
                    }
                    .map(|mut lookups| {
                        lookups.extend(looked_up);
                        match &view {
                            Some(v) => lookups.into_iter().filter(|l| !v.identifiers.contains(l)).collect::<Vec<_>>(),
                            None => {
                                let identifiers = source_identifiers(&self.module.src);
                                lookups.into_iter().filter(|l| !identifiers.contains(l)).collect::<Vec<_>>()
                            }
                        }
                    });
                    match checked {
                        Ok((delta, warnings, replayed_items)) => {
                            if let Some(guard) = shared_guard {
                                guard.finish(SharedDeltaEntry {
                                    canon_order: self.canon_order.clone(),
                                    delta: Arc::new(delta.clone()),
                                    warnings: warnings.clone(),
                                    lookups: lookups.clone(),
                                });
                            }
                            let state = Some(elab.semantic_image());
                            let record = self.world_view.as_mut().zip(view.zip(lookups)).and_then(|((w, m), (view, lookups))| {
                                stats::timed(stats::Timer::ImageRelocate, || {
                                    world_record(w, m, self.start, &delta, &view, lookups)
                                })
                            });
                            let source = self.source.expect("source key for cacheable module");
                            let hit = match stats::timed(stats::Timer::ImagePublish, || {
                                images.publish_world_with_content(
                                    self.key,
                                    &delta,
                                    &warnings,
                                    SemanticsIdentity::current(),
                                    record.as_ref().map(|r| (source, r)),
                                )
                            }) {
                                Ok((identity, content)) => {
                                    if let Some(tactic) = &self.tactic {
                                        let _ = images.publish_latest(&self.module.name, &tactic.keyed, self.key);
                                    }
                                    if let Some(gate) = elab.gate()
                                        && let Some(replay) = replay_key_for_deps(
                                            self.base_len,
                                            &self.canon_deps,
                                            &content,
                                            delta.opened_dependencies_count(),
                                        )
                                    {
                                        gate.replay_accepted(&replay);
                                    }
                                    Some(Hit { content, identity })
                                }
                                Err(error) => {
                                    notices.push(CacheNotice {
                                        module: self.module.name.clone(),
                                        kind: CacheNoticeKind::PublishFailed,
                                        error: error.to_string(),
                                    });
                                    None
                                }
                            };
                            (
                                ModuleOutcome {
                                    errors: Vec::new(),
                                    warnings,
                                    replayed: false,
                                    replayed_items,
                                    forced_items: 0,
                                    expected_refusals: 0,
                                    notices,
                                },
                                Some(delta),
                                state,
                                hit,
                                record,
                                false,
                                replayed_items,
                            )
                        }
                        Err((errors, warnings)) => (
                            ModuleOutcome {
                                errors,
                                warnings,
                                replayed: false,
                                replayed_items: 0,
                                forced_items: 0,
                                expected_refusals: 0,
                                notices,
                            },
                            None,
                            None,
                            None,
                            None,
                            false,
                            0,
                        ),
                    }
                    }
                }
            } else {
                let shared_key = SharedDeltaKey {
                    key: self.key,
                    review_lints: self.review_lints,
                    meaning_check: self.meaning_check,
                };
                let mut shared_reused = None;
                let shared_guard = if let Some(shared) = self.shared_deltas.as_ref() {
                    match shared.acquire(shared_key) {
                        SharedDeltaSlot::Hit(entry) => {
                            if entry.canon_order == self.canon_order
                                && let Some(delta) = entry.delta.over_prefix(elab.psi().clone())
                                && stats::timed(stats::Timer::ImageRecheck, || {
                                    elab.replay_module_delta(&delta, &self.dependencies)
                                })
                                .is_ok()
                            {
                                elab.take_omega_reports();
                                elab.take_warnings();
                                let state = Some(elab.semantic_image());
                                shared_reused = Some((
                                    ModuleOutcome {
                                        errors: Vec::new(),
                                        warnings: entry.warnings,
                                        replayed: false,
                                        replayed_items: 0,
                                        forced_items: 0,
                                        expected_refusals: 0,
                                        notices: std::mem::take(&mut notices),
                                    },
                                    Some(delta),
                                    state,
                                    None,
                                    None,
                                    false,
                                    0,
                                ));
                            }
                            None
                        }
                        SharedDeltaSlot::Build(guard) => {
                            if !self.review_lints
                                && !self.meaning_check
                                && let Some((delta, warnings, lookups, _)) =
                                    shared.try_load_fallback(self.key, elab.psi(), self.module.src.len(), ImageFreshness::Exact)
                                && stats::timed(stats::Timer::ImageRecheck, || {
                                    elab.replay_module_delta(&delta, &self.dependencies)
                                })
                                .is_ok()
                            {
                                elab.take_omega_reports();
                                elab.take_warnings();
                                guard.finish(SharedDeltaEntry {
                                    canon_order: self.canon_order.clone(),
                                    delta: Arc::new(delta.clone()),
                                    warnings: warnings.clone(),
                                    lookups,
                                });
                                let state = Some(elab.semantic_image());
                                shared_reused = Some((
                                    ModuleOutcome {
                                        errors: Vec::new(),
                                        warnings,
                                        replayed: false,
                                        replayed_items: 0,
                                        forced_items: 0,
                                        expected_refusals: 0,
                                        notices: std::mem::take(&mut notices),
                                    },
                                    Some(delta),
                                    state,
                                    None,
                                    None,
                                    false,
                                    0,
                                ));
                                None
                            } else {
                                Some(guard)
                            }
                        }
                    }
                } else {
                    None
                };
                if let Some(res) = shared_reused {
                    res
                } else {
                let hot_prev = self
                    .hot_previous
                    .as_ref()
                    .and_then(|hp| hp.delta.over_prefix(elab.psi().clone()));
                let checked = self.elaborate_in(&mut elab, hot_prev.as_ref());
                match checked {
                    Ok((delta, warnings, replayed_items)) => {
                        if let Some(guard) = shared_guard {
                            guard.finish(SharedDeltaEntry {
                                canon_order: self.canon_order.clone(),
                                delta: Arc::new(delta.clone()),
                                warnings: warnings.clone(),
                                lookups: None,
                            });
                        }
                        let state = Some(elab.semantic_image());
                        (
                            ModuleOutcome {
                                errors: Vec::new(),
                                warnings,
                                replayed: false,
                                replayed_items,
                                forced_items: 0,
                                expected_refusals: 0,
                                notices,
                            },
                            Some(delta),
                            state,
                            None,
                            None,
                            false,
                            replayed_items,
                        )
                    }
                    Err((errors, warnings)) => (
                        ModuleOutcome {
                            errors,
                            warnings,
                            replayed: false,
                            replayed_items: 0,
                            forced_items: 0,
                            expected_refusals: 0,
                            notices,
                        },
                        None,
                        None,
                        None,
                        None,
                        false,
                        0,
                    ),
                }
                }
            }
        };
        let worker_stats = stats::collect_worker_finish(mark);
        CompletedModule {
            index: self.index,
            module: self.module,
            lint_profile: self.lint_profile,
            imports: self.imports,
            canon_order: self.canon_order,
            canon_spine: self.canon_spine,
            key: self.key,
            outcome,
            delta,
            state,
            hit,
            world_record,
            was_hit,
            replayed_items,
            tactic_keyed,
            stats: worker_stats,
        }
    }
}

/// Single-pass scan returning `(written_and_path_imports, tactic_imports)`
/// without running `leading_imports` twice. `known` picks the longest
/// resolving module prefix for each written path (`regex::dfa::accepts` ->
/// `"regex/dfa"`, while `m::f::pos` falls back to `"m"`).
fn scan_module_imports_known(
    name: &str,
    src: &str,
    known: impl Fn(&str) -> bool,
) -> (Vec<String>, Vec<String>) {
    let mut imports = Vec::new();
    let mut tactics = Vec::new();
    let mut bound_quals = Vec::new();
    for imp in heather_syntax::leading_imports(src) {
        let Ok(canon) = heather_elab::resolve_relative_module_name(name, &imp.module) else {
            continue;
        };
        if imp.tactic {
            tactics.push(canon);
        } else {
            let short = imp
                .alias
                .as_ref()
                .map(|(a, _)| a.as_str())
                .unwrap_or_else(|| heather_elab::module_leaf(&canon));
            if !bound_quals.iter().any(|q| q == short) {
                bound_quals.push(short.to_string());
            }
            if canon != heather_elab::PRELUDE_MODULE {
                imports.push(canon);
            }
        }
    }
    for raw in heather_syntax::written_paths(src) {
        let mut candidate: &str = &raw;
        loop {
            if let Some(canon) = heather_elab::resolve_relative_prefix(name, candidate) {
                if canon == name
                    || canon == heather_elab::PRELUDE_MODULE
                    || imports.contains(&canon)
                    || tactics.contains(&canon)
                    || (!candidate.contains("::")
                        && candidate != "self"
                        && candidate != "super"
                        && bound_quals.iter().any(|q| q == &canon))
                {
                    break;
                }
                if known(&canon) {
                    imports.push(canon);
                    break;
                }
            }
            match candidate.rsplit_once("::") {
                Some((shorter, _)) => candidate = shorter,
                None => break,
            }
        }
    }
    (imports, tactics)
}

fn scan_module_imports(name: &str, src: &str) -> (Vec<String>, Vec<String>) {
    let mut imports = Vec::new();
    let mut tactics = Vec::new();
    let mut bound_quals = Vec::new();
    for imp in heather_syntax::leading_imports(src) {
        let Ok(canon) = heather_elab::resolve_relative_module_name(name, &imp.module) else {
            continue;
        };
        if imp.tactic {
            tactics.push(canon);
        } else {
            let short = imp
                .alias
                .as_ref()
                .map(|(a, _)| a.as_str())
                .unwrap_or_else(|| heather_elab::module_leaf(&canon));
            if !bound_quals.iter().any(|q| q == short) {
                bound_quals.push(short.to_string());
            }
            if canon != heather_elab::PRELUDE_MODULE {
                imports.push(canon);
            }
        }
    }
    for raw in heather_syntax::written_paths(src) {
        let mut candidate: &str = &raw;
        loop {
            if let Some(canon) = heather_elab::resolve_relative_prefix(name, candidate) {
                if !candidate.contains("::")
                    && candidate != "self"
                    && candidate != "super"
                    && bound_quals.iter().any(|q| q == &canon)
                {
                    break;
                }
                if canon != name
                    && canon != heather_elab::PRELUDE_MODULE
                    && !imports.contains(&canon)
                    && !tactics.contains(&canon)
                {
                    imports.push(canon);
                }
            }
            match candidate.rsplit_once("::") {
                Some((shorter, _)) => candidate = shorter,
                None => break,
            }
        }
    }
    (imports, tactics)
}

/// The modules module `name` imports: [`written_imports`], plus the common
/// prelude when `common_earlier` — when the run's order has the common prelude
/// before this module, which the loader arranges for every module outside
/// its closure, and the elaborator reads the same way
/// (issues/std-prelude-facade.md).
pub fn module_imports(name: &str, src: &str, common_earlier: bool) -> Vec<String> {
    let (mut imports, _) = scan_module_imports(name, src);
    let common = heather_elab::COMMON_MODULE;
    if common_earlier && name != common && !imports.iter().any(|m| m == common) {
        imports.push(common.to_string());
    }
    imports
}

/// The modules a source imports, as written, the prelude aside: its import
/// lines and nothing after them (`heather_syntax::leading_imports`), which is
/// what the loader read. Its tactic-only imports are not among them
/// ([`tactic_imports`]).
pub fn written_imports(src: &str) -> Vec<String> {
    heather_syntax::leading_imports(src)
        .into_iter()
        .filter(|imp| imp.module != heather_elab::PRELUDE_MODULE && !imp.tactic)
        .map(|imp| heather_elab::canonical_module_name(&imp.module))
        .collect()
}

/// The modules a source imports for its tactics only (`import m for
/// tactics;`, issues/tactic-only-imports.md): loaded before it, in the world
/// it is elaborated in, and in no world built on it.
pub fn tactic_imports(src: &str) -> Vec<String> {
    heather_syntax::leading_imports(src)
        .into_iter()
        .filter(|imp| imp.tactic)
        .map(|imp| heather_elab::canonical_module_name(&imp.module))
        .collect()
}

/// [`tactic_imports`] resolved against `module` so relative `self::` /
/// `super::` tactic-only imports normalize to their canonical module names.
pub fn tactic_imports_of(module: &str, src: &str) -> Vec<String> {
    heather_syntax::leading_imports(src)
        .into_iter()
        .filter(|imp| imp.tactic)
        .filter_map(|imp| heather_elab::resolve_relative_module_name(module, &imp.module).ok())
        .collect()
}

/// Classify which modules in a topologically ordered load are reached **solely**
/// via `import … for tactics;` edges from the roots (`is_root`).
///
/// Any module with `mask[i] == true` is neither a root nor in the canonical
/// world `canon(M)` of any ordinarily reachable module `M`, so on a warm cache
/// hit it can be deferred with a 192-byte `.hmi` header peek and materialized
/// on demand only if a dependent misses the cache (`issues/lazy-closure-module-loading.md`).
pub fn tactic_only_mask(
    modules: &[Module],
    imports: &[Vec<String>],
    is_root: impl Fn(usize, &Module) -> bool,
) -> Vec<bool> {
    let n = modules.len();
    let position: HashMap<&str, usize> =
        modules.iter().enumerate().map(|(i, m)| (m.name.as_str(), i)).collect();
    let mut ordinary = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    for (i, m) in modules.iter().enumerate() {
        if is_root(i, m) {
            ordinary[i] = true;
            stack.push(i);
        }
    }
    while let Some(i) = stack.pop() {
        let tactics = tactic_imports_of(&modules[i].name, &modules[i].src);
        for d in &imports[i] {
            if tactics.contains(d) {
                continue;
            }
            if let Some(&j) = position.get(d.as_str())
                && !ordinary[j]
            {
                ordinary[j] = true;
                stack.push(j);
            }
        }
    }
    ordinary.into_iter().map(|o| !o).collect()
}

/// [`SemanticSession::key_dependencies`] over any table of identities: the
/// session's and the build planner's keys agree.
fn key_dependencies_over(
    canon: &[String],
    wide: Option<&[String]>,
    identity: &dyn Fn(&str) -> [u8; 32],
) -> ModuleDependencyIdentity {
    let mut ids: Vec<[u8; 32]> = canon.iter().map(|m| identity(m)).collect();
    if let Some(wide) = wide {
        let held: HashSet<&String> = canon.iter().collect();
        ids.push(heather_cache::sha256::sha256(b"heather/tactic-world/1"));
        ids.extend(wide.iter().filter(|m| !held.contains(m)).map(|m| identity(m)));
    }
    ModuleDependencyIdentity::new(ids)
}

/// The canonical order of the closure of a module with these imports
/// (`docs/infrastructure/module-dag-design.md` §2): the largest import's order and that
/// import (the least name on a tie), then the rest of the closure depth
/// first over the other imports in their sorted order. `order_of` and
/// `imports_of` give each module below it its own order and its sorted
/// imports. The session and the build planner share it, so they agree on
/// every key.
fn canon_over<'a>(
    imports: &[String],
    order_of: &dyn Fn(&str) -> &'a Arc<Vec<String>>,
    imports_of: &dyn Fn(&str) -> &'a [String],
) -> Canon {
    let Some(big) = imports.iter().max_by(|a, b| order_of(a).len().cmp(&order_of(b).len()).then(b.cmp(a))) else {
        return Canon::default();
    };
    let mut order: Vec<String> = (**order_of(big)).clone();
    order.push(big.clone());
    let spine = order.len();
    let mut placed: HashSet<String> = order.iter().cloned().collect();
    fn visit<'a>(
        imports_of: &dyn Fn(&str) -> &'a [String],
        m: &str,
        placed: &mut HashSet<String>,
        order: &mut Vec<String>,
    ) {
        if placed.contains(m) {
            return;
        }
        for d in imports_of(m) {
            visit(imports_of, d, placed, order);
        }
        placed.insert(m.to_string());
        order.push(m.to_string());
    }
    for m in imports {
        visit(imports_of, m, &mut placed, &mut order);
    }
    Canon { order: Arc::new(order), spine }
}

fn internal_failure(module: &str, why: String) -> ModuleOutcome {
    ModuleOutcome {
        errors: vec![ElabError::Elab {
            msg: format!("module `{module}` could not be placed in its world: {why}"),
            span: heather_syntax::Span { start: 0, end: 0 },
        }],
        warnings: Vec::new(),
        replayed: false,
        replayed_items: 0,
        forced_items: 0,
        expected_refusals: 0,
        notices: Vec::new(),
    }
}

/// Persist any newly-materialized Merkle slots back onto `done[m].hashes`
/// so later modules in the same session inherit them without re-hashing.
fn save_world_hashes(done: &mut HashMap<String, Finished>, world: &[WorldModule], slots: &[PrefixSlot]) {
    for wm in world {
        if wm.name == BASE_MODULE {
            continue;
        }
        let Some(f) = done.get_mut(&wm.name) else { continue };
        let slice = &slots[wm.range.clone()];
        let new_count = slice.iter().filter(|&&s| s != PrefixSlot::Uncomputed).count();
        if new_count == 0 {
            continue;
        }
        let old_count = f
            .hashes
            .as_ref()
            .map_or(0, |h| h.iter().filter(|&&s| s != PrefixSlot::Uncomputed).count());
        if new_count > old_count {
            f.hashes = Some(Arc::new(slice.to_vec()));
        }
    }
}

/// Content hashes for `range` of `psi`, appended to `merkle`, which holds
/// the hashes of everything before it.
/// An assumption hashes in its own domain, as in the verdict store: a
/// theorem turned into an assumption of the same statement is a change.
fn hash_bindings(elab: &Elaborator, psi: &GlobalCtx, range: Range<usize>, merkle: &mut Vec<Option<Hash>>) {
    for at in range {
        let binding = psi.bindings.get(at).expect("in the world");
        let h = if elab.is_assumption_at(at) {
            merkle::assumption_interface_hash(merkle, binding)
        } else {
            merkle::interface_hash(merkle, binding)
        };
        merkle.push(h);
    }
}

/// The registry digest and name digest of the world under `module`
/// (`docs/infrastructure/module-interface-cutoff-design.md` §2); `None` when some part
/// of it cannot be hashed, which only ever costs a relocation.
fn observe_world(world: &[WorldModule], merkle: &mut WorldMerkle, elab: &Elaborator, module: &Module) -> Option<WorldView> {
    let mut registry = Sha256::new();
    registry.update(b"heather/world-registry/1\0");
    for m in world {
        match &m.registry {
            None => {
                put_str(&mut registry, &m.name);
                merkle.ensure_range(m.range.clone());
                for at in m.range.clone() {
                    registry.update(&merkle.slots[at].to_option()?);
                }
            }
            Some(part) if part.is_inert() => {}
            Some(_) => {
                put_str(&mut registry, &m.name);
                registry.update(&m.registry_digest(merkle)?);
            }
        }
    }
    Some(WorldView {
        registry: registry.finish(),
        names: elab.name_world(),
        identifiers: source_identifiers(&module.src),
    })
}

/// The digest of what the identifiers of `view` and `lookups` resolve to
/// in its names: every declaration whose last segment is one of them,
/// with its content hash, and every module named by one.
fn names_digest(world: &[WorldModule], merkle: &mut WorldMerkle, view: &WorldView, lookups: &[String]) -> Option<Hash> {
    let lookups: BTreeSet<&str> = lookups.iter().map(String::as_str).collect();
    let wanted = |name: &str| view.identifiers.contains(name) || lookups.contains(name);
    let observed = view.names.observations(&wanted);
    let mut names = Sha256::new();
    names.update(b"heather/world-names/2\0");
    names.update(&(observed.bytes.len() as u64).to_le_bytes());
    names.update(&observed.bytes);
    for at in observed.globals {
        names.update(&merkle.ensure(at)?);
    }
    // A module name it wrote or looked up is a qualifier it may have
    // resolved.
    for m in world {
        if wanted(&m.name) {
            put_str(&mut names, &m.name);
        }
    }
    Some(names.finish())
}

/// The world record a published image of `delta` carries: its
/// dependency references by content, and the digests of `view`.
fn world_record(
    world: &[WorldModule],
    merkle: &mut WorldMerkle,
    base: usize,
    delta: &ModuleDelta,
    view: &WorldView,
    lookups: Vec<String>,
) -> Option<WorldRecord> {
    let mut references = Vec::new();
    let refs = match delta.dependency_references() {
        Ok(refs) => refs,
        Err(e) => {
            if std::env::var_os("HEATHER_RELOCATION_DEBUG").is_some() {
                eprintln!("relocation-debug {}: no record: {e}", delta.module());
            }
            return None;
        }
    };
    for at in refs {
        let module = world.partition_point(|m| m.range.end <= at);
        let m = world.get(module).filter(|m| m.range.contains(&at))?;
        let hash = merkle.ensure(at)?;
        let same = m.index(merkle).get(&hash)?;
        references.push(WorldReference {
            abs: at as u64,
            module: module as u32,
            hash,
            rank: same.binary_search(&at).ok()? as u32,
            count: same.len() as u32,
        });
    }
    Some(WorldRecord {
        base: base as u64,
        modules: world.iter().map(|m| m.name.clone()).collect(),
        references,
        registry: view.registry,
        names: names_digest(world, merkle, view, &lookups)?,
        lookups,
    })
}

impl WorldModule {
    fn new(name: String, range: Range<usize>, registry: Option<Arc<RegistryPart>>) -> Self {
        Self { name, range, registry, digest: OnceLock::new(), index: OnceLock::new() }
    }

    fn registry_digest(&self, merkle: &mut WorldMerkle) -> Option<Hash> {
        *self.digest.get_or_init(|| {
            let projection = self.registry.as_ref()?.projection(&mut MerkleHasher(merkle))?;
            Some(heather_cache::sha256::sha256(&projection))
        })
    }

    fn registry_digest_mapped(&self, merkle: &mut WorldMerkle, own_to_canon: &[usize]) -> Option<Hash> {
        *self.digest.get_or_init(|| {
            let mut hasher = MappedMerkleHasher::new(merkle, own_to_canon);
            let projection = self.registry.as_ref()?.projection(&mut hasher)?;
            Some(heather_cache::sha256::sha256(&projection))
        })
    }

    fn index(&self, merkle: &mut WorldMerkle) -> &HashMap<Hash, Vec<usize>> {
        self.index.get_or_init(|| {
            merkle.ensure_range(self.range.clone());
            let mut index: HashMap<Hash, Vec<usize>> = HashMap::new();
            for at in self.range.clone() {
                if let Some(hash) = merkle.slots.get(at).copied().and_then(PrefixSlot::to_option) {
                    index.entry(hash).or_default().push(at);
                }
            }
            index
        })
    }
}

fn put_str(h: &mut Sha256, s: &str) {
    h.update(&(s.len() as u64).to_le_bytes());
    h.update(s.as_bytes());
}

/// Where a module stands in a [`BuildPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildState {
    /// Its image is in the store.
    Built,
    /// Every module of its closure is built and it is not: checking it now
    /// elaborates it over images.
    Ready,
    /// Some module of its closure is not built yet.
    Waiting,
}

/// The modules of a load that have no image yet, found without loading
/// anything (`docs/infrastructure/module-dag-design.md` §12): a module's key is its source,
/// its lint profile and the interface hashes of its closure's images, which
/// their headers record, so the keys can be chained up the import graph by
/// reading headers. A scheduler checks the ready modules one process each and
/// refreshes the plan as they land.
pub struct BuildPlan {
    images: ModuleImageCache,
    freshness: ImageFreshness,
    modules: Vec<Module>,
    imports: Vec<Vec<String>>,
    canon: Vec<Canon>,
    /// Per module with tactic-only imports that widen its world, that
    /// world's order (issues/tactic-only-imports.md): its key covers it, and
    /// it waits for those modules too.
    wide: Vec<Option<Arc<Vec<String>>>>,
    /// The tactic-only imports, which it waits for but no importer's world
    /// is taken over.
    tactics: Vec<Vec<String>>,
    at: HashMap<String, usize>,
    identity: Vec<Option<Hash32>>,
    state: Vec<BuildState>,
}

type Hash32 = [u8; 32];

impl BuildPlan {
    /// `modules` in the loader's order (every import before its importer).
    pub fn new(cache_dir: PathBuf, freshness: ImageFreshness, modules: Vec<Module>) -> Self {
        let at: HashMap<String, usize> = modules.iter().enumerate().map(|(i, m)| (m.name.clone(), i)).collect();
        let mut imports: Vec<Vec<String>> = Vec::with_capacity(modules.len());
        let mut canon: Vec<Canon> = Vec::with_capacity(modules.len());
        let mut wide: Vec<Option<Arc<Vec<String>>>> = Vec::with_capacity(modules.len());
        let mut tactics_of: Vec<Vec<String>> = Vec::with_capacity(modules.len());
        let common_at = at.get(heather_elab::COMMON_MODULE).copied();
        for (i, m) in modules.iter().enumerate() {
            let common_earlier = common_at.is_some_and(|c| c < i);
            let (mut written, mut tactics) =
                scan_module_imports_known(&m.name, &m.src, |d| at.get(d).is_some_and(|&j| j < i));
            let common = heather_elab::COMMON_MODULE;
            if common_earlier && m.name != common && !written.iter().any(|x| x == common) {
                written.push(common.to_string());
            }
            written.retain(|d| at.get(d).is_some_and(|&j| j < i));
            written.sort();
            written.dedup();
            let c = canon_over(&written, &|d| &canon[at[d]].order, &|d| &imports[at[d]]);
            tactics.retain(|d| at.get(d).is_some_and(|&j| j < i));
            tactics.sort();
            tactics.dedup();
            let w = (!tactics.is_empty()).then(|| {
                let mut all: Vec<String> = written.iter().chain(&tactics).cloned().collect();
                all.sort();
                all.dedup();
                canon_over(&all, &|d| &canon[at[d]].order, &|d| &imports[at[d]]).order
            });
            let held: HashSet<&String> = c.order.iter().collect();
            wide.push(w.filter(|w| w.iter().any(|d| !held.contains(d))));
            tactics_of.push(tactics);
            imports.push(written);
            canon.push(c);
        }
        let n = modules.len();
        let mut plan = Self {
            images: ModuleImageCache::new(cache_dir),
            freshness,
            modules,
            imports,
            canon,
            wide,
            tactics: tactics_of,
            at,
            identity: vec![None; n],
            state: vec![BuildState::Waiting; n],
        };
        plan.refresh();
        plan
    }

    /// Read the headers of the modules not yet known built, in order.
    pub fn refresh(&mut self) {
        for i in 0..self.modules.len() {
            if self.state[i] == BuildState::Built {
                continue;
            }
            let wide = self.wide[i].as_deref().map(Vec::as_slice);
            let known = self.canon[i].order.iter().chain(wide.into_iter().flatten()).all(|d| self.identity[self.at[d]].is_some());
            if !known {
                self.state[i] = BuildState::Waiting;
                continue;
            }
            let m = &self.modules[i];
            let keyed = key_dependencies_over(&self.canon[i].order, wide, &|d| self.identity[self.at[d]].expect("known"));
            let key = ModuleCacheKey::for_source(&m.name, &m.src, &keyed, m.lint_profile());
            match self.images.recorded_interface(key, self.freshness) {
                Some(id) => {
                    self.identity[i] = Some(id);
                    self.state[i] = BuildState::Built;
                }
                None => self.state[i] = BuildState::Ready,
            }
        }
    }

    pub fn modules(&self) -> &[Module] {
        &self.modules
    }

    pub fn state(&self, i: usize) -> BuildState {
        self.state[i]
    }

    /// The modules `i` imports, as indices: its tactic-only imports too,
    /// which must be built before it is.
    pub fn imports(&self, i: usize) -> impl Iterator<Item = usize> + '_ {
        self.imports[i].iter().chain(&self.tactics[i]).map(|d| self.at[d])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CleanSource {
    Hmi([u8; 32]),
    DeclCache([u8; 32]),
}

impl CleanSource {
    fn hash(self) -> [u8; 32] {
        match self {
            CleanSource::Hmi(h) | CleanSource::DeclCache(h) => h,
        }
    }
}

struct CleanProbeEntry {
    clean: Option<CleanSource>,
    /// True when a `.hmi` file exists at the exact `ModuleCacheKey` path even
    /// though `peek_clean_interface` rejected it (corrupt, refused, or stale).
    unclean_hmi_present: bool,
    /// True when a `.latest` previous-image pointer exists for this module over
    /// its dependency world.
    has_previous_hmi: bool,
    canon_order: Arc<Vec<String>>,
    wide_order: Option<Arc<Vec<String>>>,
}

fn latest_hmi_exists(
    cache_dir: &std::path::Path,
    module: &str,
    dependencies: &ModuleDependencyIdentity,
) -> bool {
    let mut h = Sha256::new();
    h.update(b"heather-module-latest-v1\0");
    h.update(&(module.len() as u64).to_le_bytes());
    h.update(module.as_bytes());
    h.update(&(dependencies.ordered_interface_hashes().len() as u64).to_le_bytes());
    for dependency in dependencies.ordered_interface_hashes() {
        h.update(dependency);
    }
    let name = format!("{}.latest", heather_cache::sha256::hex(&h.finish()));
    cache_dir.join("modules-v1").join(&name).exists()
        || heather_cache::readonly_dir().is_some_and(|ro| ro.join("modules-v1").join(&name).exists())
}

fn probe_clean_closure_detailed(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
) -> Vec<CleanProbeEntry> {
    let images = ModuleImageCache::new(cache_dir.to_path_buf());
    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    let at: HashMap<&str, usize> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), i))
        .collect();
    let common_at = at.get(heather_elab::COMMON_MODULE).copied();
    let mut imports: Vec<Vec<String>> = Vec::with_capacity(modules.len());
    let mut canon: Vec<Canon> = Vec::with_capacity(modules.len());
    let mut entries: Vec<CleanProbeEntry> = Vec::with_capacity(modules.len());

    for (i, m) in modules.iter().enumerate() {
        let common_earlier = common_at.is_some_and(|c| c < i);
        let (mut written, mut tactics) =
            scan_module_imports_known(&m.name, &m.src, |d| at.get(d).is_some_and(|&j| j < i));
        let common = heather_elab::COMMON_MODULE;
        if common_earlier && m.name != common && !written.iter().any(|x| x == common) {
            written.push(common.to_string());
        }
        written.retain(|d| at.get(d.as_str()).is_some_and(|&j| j < i));
        written.sort();
        written.dedup();
        let c = canon_over(&written, &|d| &canon[at[d]].order, &|d| &imports[at[d]]);
        tactics.retain(|d| at.get(d.as_str()).is_some_and(|&j| j < i));
        tactics.sort();
        tactics.dedup();
        let wide = (!tactics.is_empty()).then(|| {
            let mut all: Vec<String> = written.iter().chain(&tactics).cloned().collect();
            all.sort();
            all.dedup();
            canon_over(&all, &|d| &canon[at[d]].order, &|d| &imports[at[d]]).order
        });
        let held: HashSet<&String> = c.order.iter().collect();
        let wide = wide.filter(|w| w.iter().any(|d| !held.contains(d)));
        let wide_slice = wide.as_deref().map(Vec::as_slice);
        let known = c
            .order
            .iter()
            .chain(wide_slice.into_iter().flatten())
            .all(|d| entries[at[d.as_str()]].clean.is_some());
        let (clean, unclean_hmi_present, has_previous_hmi) = if known {
            let keyed = key_dependencies_over(&c.order, wide_slice, &|d| {
                entries[at[d]].clean.expect("known").hash()
            });
            let key = ModuleCacheKey::for_source(&m.name, &m.src, &keyed, lint_profiles[i]);
            let prev_hmi = latest_hmi_exists(cache_dir, &m.name, &keyed);
            if let Some(h) = images.peek_clean_interface(key, freshness) {
                (Some(CleanSource::Hmi(h)), false, prev_hmi)
            } else if images.path(key).exists() {
                (None, true, prev_hmi)
            } else if let Some(h) = dcache.peek_clean_module_interface(key, freshness) {
                (Some(CleanSource::DeclCache(h)), false, prev_hmi)
            } else {
                (None, false, prev_hmi)
            }
        } else {
            (None, false, false)
        };
        imports.push(written);
        let canon_order = Arc::clone(&c.order);
        canon.push(c);
        entries.push(CleanProbeEntry {
            clean,
            unclean_hmi_present,
            has_previous_hmi,
            canon_order,
            wide_order: wide,
        });
    }
    entries
}

/// Header-only probe over an acyclic closure (`modules` in topological order,
/// dependencies before importers): returns each module's verified clean
/// interface hash from either `.hmi` or `DeclRecordCache` clean stamps (zero
/// refusals, matching `freshness`), or `None` if it or any dependency lacks
/// such a verified artifact.
pub fn probe_clean_closure(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
) -> Vec<Option<[u8; 32]>> {
    probe_clean_closure_detailed(cache_dir, freshness, modules, lint_profiles)
        .into_iter()
        .map(|e| e.clean.map(CleanSource::hash))
        .collect()
}

/// [`heather_elab::gate::KernelGate`] wrapper for `heather check --only` that
/// forces named declarations (and any `#`-suffixed auxiliary obligations they
/// generate) through the real kernel on every run, swallows their `accepted`
/// callback so the verdict store never learns they passed, and counts how many
/// forced declarations actually hit the kernel gate.
pub struct CountingExceptGate {
    inner: Arc<dyn heather_elab::gate::KernelGate>,
    names: BTreeSet<String>,
    forced_checks: Arc<std::sync::atomic::AtomicUsize>,
}

impl CountingExceptGate {
    pub fn new(
        inner: Arc<dyn heather_elab::gate::KernelGate>,
        names: BTreeSet<String>,
    ) -> (Self, Arc<std::sync::atomic::AtomicUsize>) {
        let forced_checks = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        (
            Self {
                inner,
                names,
                forced_checks: Arc::clone(&forced_checks),
            },
            forced_checks,
        )
    }

    fn matches(&self, name: &str) -> bool {
        self.names.contains(name)
            || name
                .split_once('#')
                .is_some_and(|(stem, _)| self.names.contains(stem))
    }
}

impl heather_elab::gate::KernelGate for CountingExceptGate {
    fn admits(&self, psi: &GlobalCtx, item: &heather_elab::gate::GateItem<'_>) -> bool {
        if self.matches(item.name) {
            self.forced_checks
                .fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            return false;
        }
        self.inner.admits(psi, item)
    }

    fn accepted(
        &self,
        psi: &GlobalCtx,
        item: &heather_elab::gate::GateItem<'_>,
        unsealed: &[usize],
        glued: &[usize],
    ) {
        if !self.matches(item.name) {
            self.inner.accepted(psi, item, unsealed, glued);
        }
    }

    fn assumption(&self, psi: &GlobalCtx, name: &str, binding: &GlobalBinding) {
        self.inner.assumption(psi, name, binding);
    }

    fn abandon(&self, psi: &GlobalCtx) {
        self.inner.abandon(psi);
    }

    fn admits_statement(&self, psi: &GlobalCtx, binding: &GlobalBinding) -> bool {
        self.inner.admits_statement(psi, binding)
    }

    fn statement_accepted(&self, psi: &GlobalCtx, binding: &GlobalBinding, unsealed: &[usize]) {
        self.inner.statement_accepted(psi, binding, unsealed);
    }

    fn fork_for_worker(&self) -> Option<Arc<dyn heather_elab::gate::KernelGate>> {
        let inner = self.inner.fork_for_worker()?;
        Some(Arc::new(Self {
            inner,
            names: self.names.clone(),
            forced_checks: Arc::clone(&self.forced_checks),
        }))
    }
}

/// Verified plan for unified demand-first `DeclRecord` replay
/// (`docs/language/modules-and-demand-roadmap.md` Wave B1).
pub struct DemandReplayPlan {
    pub exact_key: heather_cache::decl_cache::SccCacheKey,
    review: bool,
    meaning_check: bool,
    tactic_only_upstream: Vec<usize>,
    probe_identities: Vec<Option<[u8; 32]>>,
    probe_is_hmi: Vec<bool>,
    canon_orders: Vec<Arc<Vec<String>>>,
    wide_orders: Vec<Option<Arc<Vec<String>>>>,
}

/// Verified plan for `heather check --only` demand-cone checking.
pub struct DemandOnlyPlan {
    pub required_items: Vec<(usize, usize)>,
}

/// Result of a demand-driven check (unified demand-first replay or
/// demand-cone `--only`).
pub enum DemandCheckOutcome {
    Ok {
        warnings: Vec<Vec<Warning>>,
        modules_replayed: usize,
        replayed_items: usize,
        deferred_tactic_modules: usize,
    },
    Err {
        fail_pos: usize,
        error: ElabError,
        /// Only one opaque theorem body changed since a verified clean check.
        isolated_proof_edit: bool,
    },
}

/// Probe whether unified demand-first `DeclRecord` replay applies to `modules`:
/// all upstream modules already have verified clean `.hmi` headers or
/// `DeclRecordCache` clean stamps, no target has a corrupt/unclean `.hmi` on
/// disk, and the target is not already a warm whole-closure `.hmi` hit.
#[allow(clippy::too_many_arguments)]
pub fn plan_demand_replay(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
    tactic_only: &[bool],
    target_indices: &[usize],
    review: bool,
    meaning_check: bool,
) -> Option<DemandReplayPlan> {
    if target_indices.is_empty() {
        return None;
    }
    let upstream_indices: Vec<usize> = (0..modules.len())
        .filter(|i| !target_indices.contains(i))
        .collect();
    let probe = probe_clean_closure_detailed(cache_dir, freshness, modules, lint_profiles);
    let all_upstream_clean = upstream_indices.iter().all(|&i| probe[i].clean.is_some());
    if !all_upstream_clean {
        return None;
    }
    // Preserve `SemanticSession` diagnostics for corrupt/stale/refused `.hmi`
    // files at an exact target key.
    if target_indices.iter().any(|&i| probe[i].unclean_hmi_present) {
        return None;
    }
    // Keep warm whole-closure `.hmi` hits on `SemanticSession` / daemon
    // `HotCache` untouched.
    let all_hmi_clean =
        !review && probe.iter().all(|e| matches!(e.clean, Some(CleanSource::Hmi(_))));
    if all_hmi_clean {
        return None;
    }

    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    let any_decl_clean = probe
        .iter()
        .any(|e| matches!(e.clean, Some(CleanSource::DeclCache(_))));
    let any_target_has_records = target_indices
        .iter()
        .any(|&i| dcache.has_module_records(&modules[i].name, freshness));
    let any_target_new_over_upstream = !upstream_indices.is_empty()
        && target_indices.iter().any(|&i| !probe[i].has_previous_hmi);
    let has_ordinary_umbrella = upstream_indices.iter().any(|&i| {
        !tactic_only[i]
            && modules[i].name != heather_elab::COMMON_MODULE
            && heather_syntax::leading_imports(&modules[i].src)
                .iter()
                .any(|imp| imp.reexport)
    });
    if !any_decl_clean
        && !any_target_has_records
        && !any_target_new_over_upstream
        && !has_ordinary_umbrella
    {
        return None;
    }

    let mut up_hasher = Sha256::new();
    up_hasher.update(b"heather/lazy-umbrella-upstream/1\0");
    up_hasher.update(&(upstream_indices.len() as u64).to_le_bytes());
    for &i in &upstream_indices {
        let name = &modules[i].name;
        up_hasher.update(&(name.len() as u64).to_le_bytes());
        up_hasher.update(name.as_bytes());
        up_hasher.update(&probe[i].clean.expect("checked clean").hash());
    }
    let upstream_digest = up_hasher.finish();
    let target_specs: Vec<(&str, &str, LintProfile)> = target_indices
        .iter()
        .map(|&i| (modules[i].name.as_str(), modules[i].src.as_str(), lint_profiles[i]))
        .collect();
    let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
        &target_specs,
        &upstream_digest,
        review,
        meaning_check,
    );
    let tactic_only_upstream = upstream_indices
        .iter()
        .copied()
        .filter(|&i| tactic_only[i])
        .collect();
    let probe_identities = probe
        .iter()
        .map(|e| e.clean.map(CleanSource::hash))
        .collect();
    let probe_is_hmi = probe
        .iter()
        .map(|e| matches!(e.clean, Some(CleanSource::Hmi(_))))
        .collect();
    let canon_orders = probe.iter().map(|e| Arc::clone(&e.canon_order)).collect();
    let wide_orders = probe.iter().map(|e| e.wide_order.clone()).collect();
    Some(DemandReplayPlan {
        exact_key,
        review,
        meaning_check,
        tactic_only_upstream,
        probe_identities,
        probe_is_hmi,
        canon_orders,
        wide_orders,
    })
}

/// Execute unified demand-first `DeclRecord` replay using `DeclRecordCache`
/// and [`Elaborator::elab_modules_on_demand`].
pub fn run_demand_replay(
    elab: &mut Elaborator,
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
    target_indices: &[usize],
    plan: &DemandReplayPlan,
) -> DemandCheckOutcome {
    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
    // Under `--review`, always elaborate target declarations fresh (replaying
    // upstream dependencies from `DeclRecordCache`) so module-level
    // `Lint::UnusedImport` and review-only lints fire faithfully without
    // serving cached exact bundles that omit module-level import warnings.
    if !plan.review
        && let Some(bundle) = dcache.load_exact(plan.exact_key, freshness)
        && let Ok(warnings) =
            heather_cache::decl_cache::replay_exact_scc(elab, &bundle, &mut psi_index)
    {
        let demanded_mods: BTreeSet<&str> =
            bundle.records.iter().map(|r| r.module.as_str()).collect();
        let deferred_tactic_modules = plan
            .tactic_only_upstream
            .iter()
            .filter(|&&i| !demanded_mods.contains(modules[i].name.as_str()))
            .count();
        return DemandCheckOutcome::Ok {
            warnings,
            modules_replayed: target_indices.len(),
            replayed_items: 0,
            deferred_tactic_modules,
        };
    }

    // Under `--review` or `--meaning-check`, elaborate target declarations
    // fresh so review-only lints and meaning checks always run on targets,
    // while still replaying upstream dependencies from `DeclRecordCache`.
    let skip_target_records = plan.review || plan.meaning_check;
    let all_specs: Vec<(&str, &str, LintProfile)> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), m.src.as_str(), lint_profiles[i]))
        .collect();
    elab.reset_value_metrics();
    let target_names: Vec<&str> = target_indices
        .iter()
        .map(|&i| all_specs[i].0)
        .collect();
    let mut provider = heather_cache::decl_cache::DemandDeclProvider::new(
        &dcache,
        freshness,
        if skip_target_records { &target_names } else { &[] },
        None,
    );
    let res = elab.elab_modules_on_demand(&all_specs, target_indices, Some(&mut provider), true);
    match res {
        Ok(outcome) => {
            elab.take_omega_reports();
            provider.publish(&outcome, elab, &target_names, (!plan.review).then_some(plan.exact_key));
            // Publish chained clean-module stamps for verified targets so
            // subsequent `--only` probes and downstream importers immediately
            // see them as verified clean without falling back to `.hmi`.
            let at: HashMap<&str, usize> = modules
                .iter()
                .enumerate()
                .map(|(i, m)| (m.name.as_str(), i))
                .collect();
            let mut identities = plan.probe_identities.clone();
            let mut sorted_targets: Vec<usize> = target_indices.to_vec();
            sorted_targets.sort_unstable();
            sorted_targets.dedup();
            for i in sorted_targets {
                if plan.probe_is_hmi[i] {
                    continue;
                }
                let wide_slice = plan.wide_orders[i].as_deref().map(Vec::as_slice);
                let deps_known = plan.canon_orders[i]
                    .iter()
                    .chain(wide_slice.into_iter().flatten())
                    .all(|d| identities[at[d.as_str()]].is_some());
                if deps_known {
                    let keyed = key_dependencies_over(&plan.canon_orders[i], wide_slice, &|d| {
                        identities[at[d]].expect("deps known")
                    });
                    let key = ModuleCacheKey::for_source(
                        &modules[i].name,
                        &modules[i].src,
                        &keyed,
                        lint_profiles[i],
                    );
                    let iface =
                        heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
                    let _ = dcache.save_clean_module_stamp(key, iface);
                    identities[i] = Some(iface);
                }
            }
            let demanded_mods: BTreeSet<&str> =
                outcome.records.iter().map(|r| r.module.as_str()).collect();
            let deferred_tactic_modules = plan
                .tactic_only_upstream
                .iter()
                .filter(|&&i| !demanded_mods.contains(modules[i].name.as_str()))
                .count();
            DemandCheckOutcome::Ok {
                warnings: outcome.warnings,
                modules_replayed: 0,
                replayed_items: outcome.replayed_items,
                deferred_tactic_modules,
            }
        }
        Err((fail_pos, error)) => {
            elab.take_omega_reports();
            elab.take_warnings();
            DemandCheckOutcome::Err { fail_pos, error, isolated_proof_edit: false }
        }
    }
}

fn static_item_name(item: &heather_syntax::Item) -> Option<&str> {
    match item {
        heather_syntax::Item::Decl(d) => Some(d.name.as_str()),
        heather_syntax::Item::Inductive(i) => Some(i.name.as_str()),
        heather_syntax::Item::Prefixed(p) => Some(p.decl.name.as_str()),
        _ => None,
    }
}

/// Probe whether `heather check --only` demand-cone checking applies: every
/// module in the closure already has a clean `.hmi` header on disk, every
/// requested `--only` module is one of `target_indices`, and every requested
/// `--only` declaration resolves cleanly to a top-level static AST item.
pub fn plan_demand_only(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
    target_indices: &[usize],
    only: &BTreeMap<String, BTreeSet<String>>,
) -> Option<DemandOnlyPlan> {
    if only.is_empty() || target_indices.is_empty() {
        return None;
    }
    // Only engage when every `--only` target module is a root target file so
    // upstream-module `--only` probes keep `SemanticSession` slice-replay counts.
    let mut only_mod_indices: Vec<(usize, &BTreeSet<String>)> = Vec::with_capacity(only.len());
    for (mod_name, decl_names) in only {
        let &mod_idx = target_indices
            .iter()
            .find(|&&i| modules[i].name == *mod_name)?;
        only_mod_indices.push((mod_idx, decl_names));
    }
    // Every module in the closure (upstream + targets) must already have a
    // clean `.hmi` header on disk; edited or unbuilt modules fall back to
    // `SemanticSession` so `check/only-no-image`, `--only-fallback`, and
    // broken-sibling detection stay exact (`docs/infrastructure/check-only-design.md`).
    let probe = probe_clean_closure(cache_dir, freshness, modules, lint_profiles);
    if !probe.iter().all(Option::is_some) {
        return None;
    }
    let mut required_items: Vec<(usize, usize)> = Vec::new();
    for (mod_idx, decl_names) in only_mod_indices {
        let file = heather_syntax::parse_file(&modules[mod_idx].src).ok()?;
        for decl_name in decl_names {
            let item_idx = file
                .items
                .iter()
                .position(|it| static_item_name(it) == Some(decl_name.as_str()))?;
            required_items.push((mod_idx, item_idx));
        }
    }
    required_items.sort_unstable();
    required_items.dedup();
    if required_items.is_empty() {
        return None;
    }
    Some(DemandOnlyPlan { required_items })
}

/// Execute `heather check --only` demand-cone checking via
/// [`Elaborator::elab_items_on_demand`] and `DeclRecordCache`.
///
/// The named `--only` declarations are always skipped by the replay provider
/// so they elaborate fresh and face the kernel gate (`CountingExceptGate`),
/// while all other demanded dependencies replay from `DeclRecordCache` when
/// cached.
pub fn run_demand_only(
    elab: &mut Elaborator,
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    modules: &[Module],
    lint_profiles: &[LintProfile],
    only: &BTreeMap<String, BTreeSet<String>>,
    plan: &DemandOnlyPlan,
) -> DemandCheckOutcome {
    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    let all_specs: Vec<(&str, &str, LintProfile)> = modules
        .iter()
        .enumerate()
        .map(|(i, m)| (m.name.as_str(), m.src.as_str(), lint_profiles[i]))
        .collect();
    elab.reset_value_metrics();
    let mut provider = heather_cache::decl_cache::DemandDeclProvider::new(
        &dcache, freshness, &[], Some(only),
    );
    let res = elab.elab_items_on_demand(&all_specs, &plan.required_items, Some(&mut provider), true);
    match res {
        Ok(outcome) => {
            elab.take_omega_reports();
            // Merge partial checks so other declarations in the same file stay cached.
            provider.publish(&outcome, elab, &[], None);
            DemandCheckOutcome::Ok {
                warnings: outcome.warnings,
                modules_replayed: 0,
                replayed_items: outcome.replayed_items,
                deferred_tactic_modules: 0,
            }
        }
        Err((fail_pos, error)) => {
            elab.take_omega_reports();
            elab.take_warnings();
            DemandCheckOutcome::Err { fail_pos, error, isolated_proof_edit: false }
        }
    }
}

/// Compare both parses so an edit cannot move a closing delimiter and
/// introduce another declaration, change a signature or alter visibility.
fn single_proof_edit(old: &str, new: &str) -> Option<(usize, isize)> {
    use heather_syntax::{DeclKind, Item, parse_file};
    if old == new || heather_syntax::written_paths(old) != heather_syntax::written_paths(new) {
        return None;
    }
    let before = parse_file(old).ok()?;
    let after = parse_file(new).ok()?;
    if before.items.len() != after.items.len() { return None; }
    for (a, b) in before.items.iter().zip(&after.items) {
        let (Item::Decl(a), Item::Decl(b)) = (a, b) else { continue };
        if a.kind != DeclKind::Theorem || b.kind != DeclKind::Theorem
            || a.name != b.name || a.span.start != b.span.start
        {
            continue;
        }
        let (x, y) = (a.body.span, b.body.span);
        if old.get(x.start..x.end)? == new.get(y.start..y.end)? { continue; }
        if old.get(..x.start)? == new.get(..y.start)? && old.get(x.end..)? == new.get(y.end..)? {
            return Some((a.span.start, new.len() as isize - old.len() as isize));
        }
        return None;
    }
    None
}

/// Verified plan for unified demand-first `DeclRecord` replay over a cyclic
/// module graph (`docs/language/modules-and-demand-roadmap.md` Waves B1 + F5).
#[derive(Clone)]
pub struct CyclicDemandReplayPlan {
    pub exact_key: heather_cache::decl_cache::SccCacheKey,
    pub ordered_indices: Vec<usize>,
    pub ordered_targets: Vec<usize>,
    upstream_digest: Hash,
    review: bool,
    meaning_check: bool,
    tactic_only_upstream: Vec<usize>,
    target_scc_keys: Vec<(Vec<usize>, ModuleCacheKey)>,
    single_target_deps: Option<ModuleDependencyIdentity>,
    prime_proofs: bool,
}

impl CyclicDemandReplayPlan {
    /// A validated daemon graph can keep its upstream identities across
    /// edits to one leaf. Recompute both source-dependent keys. The caller
    /// has matched every lint profile and the canonical store.
    pub fn for_leaf_edit(
        &self,
        previous: &crate::loader::CyclicGraph,
        current: &crate::loader::CyclicGraph,
        target: usize,
        profile: LintProfile,
        checkpoint: &heather_cache::decl_cache::ResidentProof,
    ) -> Option<Self> {
        let deps = self.single_target_deps.as_ref()?;
        let before = &previous.graph.modules;
        let after = &current.graph.modules;
        if self.ordered_targets.len() != 1 || self.ordered_indices[self.ordered_targets[0]] != target
            || before.len() != after.len() || previous.sccs != current.sccs
            || previous.graph.imports != current.graph.imports
            || !before.iter().zip(after).enumerate().all(|(i, (a, b))|
                a.name == b.name && a.path == b.path && (i == target || a.src == b.src))
        {
            return None;
        }
        let m = &after[target];
        if before[target].src == m.src { return Some(self.clone()); }
        let ord = self.ordered_targets[0];
        let local = checkpoint.local_body_edit(ord, &m.src)
            && checkpoint.local_body_edit(ord, &before[target].src);
        let prime_proofs = if local {
            self.prime_proofs
        } else {
            if tactic_imports_of(&m.name, &m.src) != tactic_imports_of(&m.name, &before[target].src) {
                return None;
            }
            cyclic_demand_options(&m.src)?.prime_proofs
        };
        let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
            &[(&m.name, &m.src, profile)], &self.upstream_digest, self.review, self.meaning_check,
        );
        let key = ModuleCacheKey::for_source(&m.name, &m.src, deps, profile);
        Some(Self { exact_key, prime_proofs, target_scc_keys: vec![(vec![target], key)], ..self.clone() })
    }
}

/// Partition `cyclic` into its maximal acyclic prefix (singleton SCCs whose
/// transitive imports are all singleton SCCs) and its cyclic suffix.
pub fn cyclic_acyclic_prefix(cyclic: &crate::loader::CyclicGraph) -> (Vec<bool>, Vec<usize>) {
    let mut is_acyclic = vec![false; cyclic.graph.modules.len()];
    let mut acyclic_order = Vec::new();
    for scc in &cyclic.sccs {
        if scc.len() == 1 {
            let i = scc[0];
            if cyclic.graph.imports[i]
                .iter()
                .all(|&d| d == i || is_acyclic[d])
            {
                is_acyclic[i] = true;
                acyclic_order.push(i);
            }
        }
    }
    (is_acyclic, acyclic_order)
}

fn cyclic_scc_deps(
    cyclic: &crate::loader::CyclicGraph,
    scc: &[usize],
    identities: &[Option<[u8; 32]>],
) -> Option<ModuleDependencyIdentity> {
    let mut ext: Vec<usize> = Vec::new();
    for &i in scc {
        for &d in &cyclic.graph.imports[i] {
            if !scc.contains(&d) {
                ext.push(d);
            }
        }
    }
    ext.sort_by(|&a, &b| cyclic.graph.modules[a].name.cmp(&cyclic.graph.modules[b].name));
    ext.dedup();
    let mut dep_ids = Vec::with_capacity(ext.len());
    for d in ext {
        let h = identities[d]?;
        let mut hasher = Sha256::new();
        hasher.update(b"heather/cyclic-dep/1\0");
        let name = &cyclic.graph.modules[d].name;
        hasher.update(&(name.len() as u64).to_le_bytes());
        hasher.update(name.as_bytes());
        hasher.update(&h);
        dep_ids.push(hasher.finish());
    }
    Some(ModuleDependencyIdentity::new(dep_ids))
}

/// Canonical `ModuleCacheKey` for an SCC in a cyclic module graph, given the
/// verified clean hashes of all earlier SCCs' modules.
pub fn cyclic_scc_clean_key(
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    scc: &[usize],
    identities: &[Option<[u8; 32]>],
) -> Option<ModuleCacheKey> {
    let deps = cyclic_scc_deps(cyclic, scc, identities)?;
    let mut members: Vec<usize> = scc.to_vec();
    members.sort_by(|&a, &b| cyclic.graph.modules[a].name.cmp(&cyclic.graph.modules[b].name));
    if members.len() == 1 {
        let i = members[0];
        let m = &cyclic.graph.modules[i];
        Some(ModuleCacheKey::for_source(&m.name, &m.src, &deps, lint_profiles[i]))
    } else {
        let mut joined_name = String::from("__scc__:");
        let mut joined_src = String::new();
        for (k, &i) in members.iter().enumerate() {
            let m = &cyclic.graph.modules[i];
            if k > 0 {
                joined_name.push('+');
            }
            joined_name.push_str(&m.name);
            joined_src.push_str(&format!(
                "{}:{}:{:?}\0{}\0",
                m.name,
                m.src.len(),
                lint_profiles[i],
                m.src
            ));
        }
        Some(ModuleCacheKey::for_source(
            &joined_name,
            &joined_src,
            &deps,
            LintProfile::Stdlib,
        ))
    }
}

/// Publish a lightweight clean-module stamp for a verified SCC in a cyclic
/// module graph and record its clean identity in `identities`.
pub fn save_cyclic_scc_clean_stamp(
    dcache: &heather_cache::decl_cache::DeclRecordCache,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    scc: &[usize],
    identities: &mut [Option<[u8; 32]>],
) -> Option<[u8; 32]> {
    let key = cyclic_scc_clean_key(cyclic, lint_profiles, scc, identities)?;
    let iface = heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
    let _ = dcache.save_clean_module_stamp(key, iface);
    for &i in scc {
        identities[i] = Some(iface);
    }
    Some(iface)
}

/// Header-only probe over a cyclic module graph: checks `.hmi` / `clean-*.hsc`
/// on the maximal acyclic prefix and `clean-*.hsc` SCC stamps on the cyclic
/// suffix, returning each module's verified clean identity hash when available.
pub fn probe_cyclic_clean_closure(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
) -> Vec<Option<[u8; 32]>> {
    let n = cyclic.graph.modules.len();
    let (is_acyclic, acyclic_order) = cyclic_acyclic_prefix(cyclic);
    let mut identities = vec![None; n];
    if !acyclic_order.is_empty() {
        let acyclic_mods: Vec<Module> = acyclic_order
            .iter()
            .map(|&i| cyclic.graph.modules[i].clone())
            .collect();
        let acyclic_profiles: Vec<LintProfile> =
            acyclic_order.iter().map(|&i| lint_profiles[i]).collect();
        let acyclic_probe =
            probe_clean_closure_detailed(cache_dir, freshness, &acyclic_mods, &acyclic_profiles);
        for (pos, &i) in acyclic_order.iter().enumerate() {
            identities[i] = acyclic_probe[pos].clean.map(CleanSource::hash);
        }
    }
    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    for scc in &cyclic.sccs {
        if scc.len() == 1 && is_acyclic[scc[0]] {
            continue;
        }
        let Some(key) = cyclic_scc_clean_key(cyclic, lint_profiles, scc, &identities) else {
            continue;
        };
        if let Some(h) = dcache.peek_clean_module_interface(key, freshness) {
            for &i in scc {
                identities[i] = Some(h);
            }
        }
    }
    identities
}

struct CyclicDemandOptions {
    prime_proofs: bool,
}

/// A reference like `m::f::schema` can require a generator in an import.
/// Demand replay must rerun that generator from the start on every missing
/// dependency. With a clean upstream graph, prefer the ordinary SCC checker
/// which can replay the complete, validated generating module instead.
/// This is a scheduling hint only. Both routes resolve names independently.
fn uses_generated_member<'a>(src: &str, imports: impl Iterator<Item = &'a Module>) -> bool {
    use heather_syntax::lexer::{lex, TokKind};
    if src.matches("::").nth(1).is_none() { return false; }
    let Ok(tokens) = lex(src) else { return false };
    let stems: BTreeSet<_> = tokens.iter().filter_map(|tok| {
        let TokKind::Ident(name) = &tok.kind else { return None };
        let (stem, _) = name.rsplit_once("::")?;
        stem.rsplit_once("::")
    }).collect();
    if stems.is_empty() { return false; }
    imports.into_iter().any(|m| {
        let name = heather_elab::surface_module_name(&m.name);
        if !stems.iter().any(|&(owner, _)| owner == name) { return false; }
        heather_syntax::parse_file(&m.src).is_ok_and(|file| file.items.iter().any(|item| {
            let stem = match item {
                heather_syntax::Item::Prefixed(p) => &p.decl.name,
                heather_syntax::Item::PrefixedRecord(p) => &p.record.name,
                _ => return false,
            };
            stems.contains(&(name.as_str(), stem.as_str()))
        }))
    })
}

fn cyclic_demand_options(src: &str) -> Option<CyclicDemandOptions> {
    use heather_syntax::Item;
    // `generate` items rely on the `tactic` protocol being registered via
    // topological module loading (even when reached transitively through a
    // helper like `derive`), so targets containing `generate` stay on the
    // topological SCC replay path.
    let file = heather_syntax::parse_file(src).ok()?;
    // A generator on a measured function can also read its generated
    // unfolding companions (e.g. f::ext and f::irrel). Those accesses are
    // registered during elaboration and have no independent demand entry.
    if file.items.iter().any(|it| match it {
        Item::Generate(_) => true,
        Item::Prefixed(p) => p.decl.decreases.is_some(),
        _ => false,
    }) { return None; }
    // Avoid decoding and preparing the whole original graph just to
    // discover a directive that prevents isolating any proof. The
    // elaborator checks eligibility again after lowering.
    let prime_proofs = !file.items.iter().any(|it| matches!(it,
        Item::UseInstance(_) | Item::Prefixed(_) | Item::PrefixedRecord(_)))
        && file.items.iter().any(|it| matches!(it, Item::Decl(d)
            if d.kind == heather_syntax::DeclKind::Theorem));
    Some(CyclicDemandOptions { prime_proofs })
}

/// Probe whether unified demand-first `DeclRecord` replay applies to a cyclic
/// module graph (for example, any client over a cyclic `common` closure or
/// cyclic facade like `std`, `data`, `analysis`, `locale`): every upstream
/// module already has a verified clean `.hmi` or `clean-*.hsc` stamp, and no
/// target shares a cyclic SCC with an upstream module.
#[allow(clippy::too_many_arguments)]
pub fn plan_cyclic_demand_replay(
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    target_indices: &[usize],
    review: bool,
    meaning_check: bool,
) -> Option<CyclicDemandReplayPlan> {
    if target_indices.is_empty() {
        return None;
    }
    let mut prime_proofs = target_indices.len() == 1;
    for &i in target_indices {
        prime_proofs &= cyclic_demand_options(&cyclic.graph.modules[i].src)?.prime_proofs;
    }
    // Every SCC touching a target must consist solely of targets so we never
    // skip elaborating a cyclic partner of an edited target.
    for scc in &cyclic.sccs {
        let any_t = scc.iter().any(|i| target_indices.contains(i));
        let all_t = scc.iter().all(|i| target_indices.contains(i));
        if any_t && !all_t {
            return None;
        }
    }
    let n = cyclic.graph.modules.len();
    let ordered_indices: Vec<usize> = cyclic.sccs.iter().flatten().copied().collect();
    if ordered_indices.len() != n {
        return None;
    }
    let mut pos_of = vec![0usize; n];
    for (pos, &orig) in ordered_indices.iter().enumerate() {
        pos_of[orig] = pos;
    }
    let ordered_targets: Vec<usize> = target_indices.iter().map(|&orig| pos_of[orig]).collect();
    let identities = probe_cyclic_clean_closure(cache_dir, freshness, cyclic, lint_profiles);
    let upstream_orig: Vec<usize> = ordered_indices
        .iter()
        .copied()
        .filter(|i| !target_indices.contains(i))
        .collect();
    if upstream_orig.is_empty() {
        return None;
    }
    if !upstream_orig.iter().all(|&i| identities[i].is_some()) {
        return None;
    }

    let mut up_hasher = Sha256::new();
    up_hasher.update(b"heather/cyclic-demand-upstream/1\0");
    up_hasher.update(&(upstream_orig.len() as u64).to_le_bytes());
    for &i in &upstream_orig {
        let name = &cyclic.graph.modules[i].name;
        up_hasher.update(&(name.len() as u64).to_le_bytes());
        up_hasher.update(name.as_bytes());
        up_hasher.update(&identities[i].expect("checked clean"));
    }
    let upstream_digest = up_hasher.finish();
    let target_specs: Vec<(&str, &str, LintProfile)> = ordered_targets
        .iter()
        .map(|&ord| {
            let orig = ordered_indices[ord];
            let m = &cyclic.graph.modules[orig];
            (m.name.as_str(), m.src.as_str(), lint_profiles[orig])
        })
        .collect();
    let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
        &target_specs,
        &upstream_digest,
        review,
        meaning_check,
    );

    if let [target] = target_indices
        && !heather_cache::decl_cache::DeclRecordCache::new(cache_dir).has_exact(exact_key)
        && uses_generated_member(&cyclic.graph.modules[*target].src,
            cyclic.graph.imports[*target].iter().map(|&i| &cyclic.graph.modules[i]))
    {
        return None;
    }

    let ordered_mods: Vec<Module> = ordered_indices
        .iter()
        .map(|&i| cyclic.graph.modules[i].clone())
        .collect();
    let ordered_imports: Vec<Vec<String>> = ordered_indices
        .iter()
        .map(|&i| {
            cyclic.graph.imports[i]
                .iter()
                .map(|&d| cyclic.graph.modules[d].name.clone())
                .collect()
        })
        .collect();
    let tactic_only = tactic_only_mask(&ordered_mods, &ordered_imports, |ord, _| {
        ordered_targets.contains(&ord)
    });
    let tactic_only_upstream: Vec<usize> = (0..n)
        .filter(|ord| !ordered_targets.contains(ord) && tactic_only[*ord])
        .collect();

    // Precompute clean-stamp keys for target SCCs whose dependencies are all
    // already known (chained through earlier target SCCs in topological order).
    let single_target_deps = match target_indices {
        [_] => cyclic_scc_deps(cyclic, target_indices, &identities),
        _ => None,
    };
    let mut stamp_identities = identities;
    let mut target_scc_keys = Vec::new();
    for scc in &cyclic.sccs {
        if scc.iter().all(|i| target_indices.contains(i)) {
            if let Some(key) = cyclic_scc_clean_key(cyclic, lint_profiles, scc, &stamp_identities) {
                let iface = heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(key);
                for &i in scc {
                    stamp_identities[i] = Some(iface);
                }
                target_scc_keys.push((scc.clone(), key));
            }
        }
    }

    Some(CyclicDemandReplayPlan {
        exact_key,
        ordered_indices,
        ordered_targets,
        upstream_digest,
        review,
        meaning_check,
        tactic_only_upstream,
        target_scc_keys,
        single_target_deps,
        prime_proofs,
    })
}

/// Execute unified demand-first `DeclRecord` replay over a cyclic module graph
/// using `DeclRecordCache` and [`Elaborator::elab_modules_on_demand`].
///
/// Returned `warnings` and `fail_pos` are indexed by `cyclic.graph.modules`
/// (original indices), matching the caller's module slice.
pub fn run_cyclic_demand_replay(
    elab: &mut Elaborator,
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    plan: &CyclicDemandReplayPlan,
) -> DemandCheckOutcome {
    run_resident_cyclic_demand_replay(elab, cache_dir, freshness, cyclic, lint_profiles, plan, None)
}

/// As above, optionally retaining one verified prefix across daemon requests.
pub fn run_resident_cyclic_demand_replay(
    elab: &mut Elaborator,
    cache_dir: &std::path::Path,
    freshness: ImageFreshness,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    plan: &CyclicDemandReplayPlan,
    mut resident: Option<&mut heather_cache::decl_cache::ResidentProof>,
) -> DemandCheckOutcome {
    let n = cyclic.graph.modules.len();
    let dcache = heather_cache::decl_cache::DeclRecordCache::new(cache_dir);
    let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
    let remap_warnings = |ordered_warns: Vec<Vec<Warning>>| -> Vec<Vec<Warning>> {
        let mut by_orig = vec![Vec::new(); n];
        for (ord, warns) in ordered_warns.into_iter().enumerate() {
            if let Some(&orig) = plan.ordered_indices.get(ord) {
                by_orig[orig] = warns;
            }
        }
        by_orig
    };

    let skip_target_records = plan.review || plan.meaning_check;
    let all_specs: Vec<(&str, &str, LintProfile)> = plan
        .ordered_indices
        .iter()
        .map(|&orig| {
            let m = &cyclic.graph.modules[orig];
            (m.name.as_str(), m.src.as_str(), lint_profiles[orig])
        })
        .collect();
    if plan.prime_proofs && !skip_target_records && freshness == ImageFreshness::Exact
        && let Some(slot) = resident.as_deref_mut()
        && let [ord] = plan.ordered_targets.as_slice()
        && dcache.exact_path(plan.exact_key).is_file()
        && let Some(check) = slot.open_original(
            &dcache, plan.exact_key, elab, &all_specs, *ord, &plan.tactic_only_upstream,
        )
    {
        return DemandCheckOutcome::Ok {
            warnings: remap_warnings(check.warnings), modules_replayed: 1, replayed_items: 0,
            deferred_tactic_modules: check.deferred_tactic_modules,
        };
    }
    // Under `--review`, always elaborate target declarations fresh (replaying
    // upstream dependencies from `DeclRecordCache`) so module-level
    // `Lint::UnusedImport` and review-only lints fire faithfully without
    // serving cached exact bundles that omit module-level import warnings.
    if !plan.review
        && let Some(bundle) = dcache.load_exact(plan.exact_key, freshness)
        && let Ok(warnings) =
            heather_cache::decl_cache::replay_exact_scc(elab, &bundle, &mut psi_index)
    {
        let demanded_mods: BTreeSet<&str> =
            bundle.records.iter().map(|r| r.module.as_str()).collect();
        let deferred_tactic_modules = plan
            .tactic_only_upstream
            .iter()
            .filter(|&&ord| {
                !demanded_mods.contains(cyclic.graph.modules[plan.ordered_indices[ord]].name.as_str())
            })
            .count();
        return DemandCheckOutcome::Ok {
            warnings: remap_warnings(warnings),
            modules_replayed: plan.ordered_targets.len(),
            replayed_items: 0,
            deferred_tactic_modules,
        };
    }

    elab.reset_value_metrics();
    let target_names: Vec<&str> = plan.ordered_targets
        .iter()
        .map(|&i| all_specs[i].0)
        .collect();
    let mut provider = heather_cache::decl_cache::DemandDeclProvider::new(
        &dcache,
        freshness,
        if skip_target_records { &target_names } else { &[] },
        None,
    );
    let mut isolated_proof_edit = false;
    // Prefixed declarations can inspect siblings. Preserve their original
    // prefix only for a verified change inside a single theorem body.
    if !skip_target_records && let [ord] = plan.ordered_targets.as_slice() {
        let (module, src, profile) = all_specs[*ord];
        if let Some(slot) = resident { provider.retain_prefix(slot, plan.prime_proofs); }
        isolated_proof_edit = provider.prepare_proof_edit(&all_specs, *ord, |old, expected, local| {
            let key = heather_cache::decl_cache::SccCacheKey::compute(
                &[(module, old, profile)], &plan.upstream_digest, false, false,
            );
            if key != expected { return None; }
            if let Some(start) = local {
                return Some((start, src.len() as isize - old.len() as isize));
            }
            single_proof_edit(old, src)
        }).is_some();
        if let Some(result) =
            provider.recheck_opaque(elab, &all_specs, *ord, plan.exact_key, &plan.tactic_only_upstream)
        {
            let checked = match result {
                Ok(checked) => checked,
                Err(error) => return DemandCheckOutcome::Err {
                    fail_pos: plan.ordered_indices[*ord], error, isolated_proof_edit,
                },
            };
            for (_, key) in &plan.target_scc_keys {
                let iface = heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(*key);
                let _ = dcache.save_clean_module_stamp(*key, iface);
            }
            return DemandCheckOutcome::Ok {
                warnings: remap_warnings(checked.warnings), modules_replayed: 0,
                replayed_items: checked.replayed_items,
                deferred_tactic_modules: checked.deferred_tactic_modules,
            };
        }
    }
    let res = elab.elab_modules_on_demand(&all_specs, &plan.ordered_targets, Some(&mut provider), true);
    match res {
        Ok(outcome) => {
            elab.take_omega_reports();
            provider.publish(&outcome, elab, &target_names, (!plan.review).then_some(plan.exact_key));
            for (_, key) in &plan.target_scc_keys {
                let iface =
                    heather_cache::decl_cache::DeclRecordCache::clean_stamp_interface(*key);
                let _ = dcache.save_clean_module_stamp(*key, iface);
            }
            let demanded_mods: BTreeSet<&str> =
                outcome.records.iter().map(|r| r.module.as_str()).collect();
            let deferred_tactic_modules = plan
                .tactic_only_upstream
                .iter()
                .filter(|&&ord| {
                    !demanded_mods
                        .contains(cyclic.graph.modules[plan.ordered_indices[ord]].name.as_str())
                })
                .count();
            DemandCheckOutcome::Ok {
                warnings: remap_warnings(outcome.warnings),
                modules_replayed: 0,
                replayed_items: outcome.replayed_items,
                deferred_tactic_modules,
            }
        }
        Err((fail_ord, error)) => {
            elab.take_omega_reports();
            elab.take_warnings();
            let fail_pos = plan.ordered_indices.get(fail_ord).copied().unwrap_or(0);
            DemandCheckOutcome::Err { fail_pos, error, isolated_proof_edit }
        }
    }
}

/// Build the per-declaration `(module::name, status)` list for a demand-cone
/// `--only` verdict.
pub fn demand_only_decls(
    only: &BTreeMap<String, BTreeSet<String>>,
    modules: &[Module],
    outcome: &DemandCheckOutcome,
) -> Vec<(String, &'static str)> {
    match outcome {
        DemandCheckOutcome::Ok { .. } => only
            .iter()
            .flat_map(|(m, names)| {
                names
                    .iter()
                    .map(move |n| (format!("{m}::{n}"), OnlyStatus::Ok.as_str()))
            })
            .collect(),
        DemandCheckOutcome::Err { fail_pos, error, .. } => {
            let fail_mod = modules.get(*fail_pos);
            let err_name = fail_mod.and_then(|m| {
                let items: Vec<(heather_syntax::Span, String)> =
                    heather_syntax::parse_file(&m.src)
                        .map(|f| {
                            f.items
                                .iter()
                                .filter_map(|it| {
                                    Some((item_span_of(it), static_item_name(it)?.to_string()))
                                })
                                .collect()
                        })
                        .unwrap_or_default();
                error_decl(error, &items)
            });
            let fail_mod_name = fail_mod.map(|m| m.name.as_str());
            let err_name_ref = err_name.as_deref();
            only.iter()
                .flat_map(|(m, names)| {
                    names.iter().map(move |n| {
                        let st = if Some(m.as_str()) == fail_mod_name
                            && err_name_ref == Some(n.as_str())
                        {
                            OnlyStatus::Failed
                        } else {
                            OnlyStatus::NotChecked
                        };
                        (format!("{m}::{n}"), st.as_str())
                    })
                })
                .collect()
        }
    }
}

fn item_span_of(item: &heather_syntax::Item) -> heather_syntax::Span {
    match item {
        heather_syntax::Item::Decl(d) => d.span,
        heather_syntax::Item::Inductive(i) => i.span,
        heather_syntax::Item::Class(c) => c.span,
        heather_syntax::Item::Instance(i) => i.span,
        heather_syntax::Item::Designation(d) => d.span,
        heather_syntax::Item::Datarepr(d) => d.span,
        heather_syntax::Item::Impl(i) => i.span,
        heather_syntax::Item::Import(i) => i.span,
        heather_syntax::Item::UseInstance(u) => u.span,
        heather_syntax::Item::Prefixed(p) => p.span,
        heather_syntax::Item::PrefixedRecord(p) => p.span,
        heather_syntax::Item::Generate(g) => g.span,
    }
}

/// Configuration for wave-parallel cyclic SCC execution ([`run_cyclic_sccs`]).
pub struct CyclicSccRunOptions<'a> {
    pub cache_dir: Option<&'a std::path::Path>,
    pub freshness: ImageFreshness,
    pub review: bool,
    pub all_warnings: bool,
    pub meaning_check: bool,
    pub expectations: bool,
    pub max_module_workers: usize,
    pub target_indices: &'a [usize],
    /// A singleton rejected during demand replay. Only recover diagnostics for it.
    pub failed_target: Option<(usize, heather_elab::ElabError)>,
}

/// One module verdict emitted by [`run_cyclic_sccs`] in strict canonical SCC order.
pub struct CyclicModuleEvent {
    /// Already matched on an exact hit. Zero means judge the diagnostics normally.
    pub expected_refusals: usize,
    pub mod_idx: usize,
    pub errors: Vec<heather_elab::ElabError>,
    pub warnings: Vec<Warning>,
}

// A negative diagnostic can depend on names that never appear in an
// accepted term. Bind refusals to the entire input graph and matcher, as
// well as the actual predecessor world at the point of replay. Never write
// a clean SCC stamp or offer these images for relocation.
fn refusal_graph_digest(cyclic: &crate::loader::CyclicGraph, profiles: &[LintProfile]) -> Hash {
    let mut domain = Sha256::new();
    domain.update(b"heather/cyclic-refusals/1\0");
    domain.update(include_bytes!("expect.rs"));
    for imports in &cyclic.graph.imports {
        domain.update(&(imports.len() as u64).to_le_bytes());
        for &idx in imports {
            domain.update(&(idx as u64).to_le_bytes());
        }
    }
    let specs: Vec<_> = cyclic.graph.modules.iter().zip(profiles)
        .map(|(m, &profile)| (m.name.as_str(), m.src.as_str(), profile))
        .collect();
    heather_cache::decl_cache::SccCacheKey::compute(&specs, &domain.finish(), false, false).0
}

/// Summary counters returned by [`run_cyclic_sccs`].
pub struct CyclicSccRunSummary {
    pub modules_replayed: usize,
    pub replayed_items: usize,
    pub any_failed: bool,
}

struct CompletedSccWork {
    scc_idx: usize,
    base_psi_len: usize,
    scc_review: bool,
    scc_id: heather_cache::decl_cache::SccId,
    result: Result<heather_elab::decl_record::CyclicElabOutcome, (usize, heather_elab::ElabError)>,
    stats: stats::ThreadStats,
}

/// Elaborate/replay all non-`handled_acyclic` SCCs in `cyclic`, running
/// independent ready SCCs concurrently on worker threads forked via O(1)
/// [`Elaborator::fork_world`] when `opts.max_module_workers > 1` and caching
/// is enabled, then replaying each completed SCC back onto `elab` via
/// [`Elaborator::replay_scc_from_prefix`] and emitting module results in
/// strict canonical SCC order.
pub fn run_cyclic_sccs(
    elab: &mut Elaborator,
    cyclic: &crate::loader::CyclicGraph,
    lint_profiles: &[LintProfile],
    handled_acyclic: &[bool],
    initial_mod_failed: &[bool],
    opts: &CyclicSccRunOptions<'_>,
    mut on_module: impl FnMut(CyclicModuleEvent) -> bool,
) -> CyclicSccRunSummary {
    let n = cyclic.graph.modules.len();
    let s_count = cyclic.sccs.len();
    let mut mod_failed = initial_mod_failed.to_vec();
    let mut any_failed = mod_failed.iter().any(|&f| f);
    let mut modules_replayed = 0usize;
    let mut replayed_items = 0usize;

    let decl_cache = opts
        .cache_dir
        .map(heather_cache::decl_cache::DeclRecordCache::new);
    let refusal_graph = OnceLock::new();
    let refusal_cache = opts.cache_dir
        .filter(|_| opts.expectations && opts.freshness == ImageFreshness::Exact
            && !opts.review && !opts.meaning_check && !check_image_identity_enabled())
        .map(|dir| ModuleImageCache::new(dir.to_path_buf()));
    let mut psi_index = heather_cache::decl_cache::PsiHashIndex::new();
    let mut clean_identities = match opts.cache_dir {
        Some(dir) => probe_cyclic_clean_closure(dir, opts.freshness, cyclic, lint_profiles),
        None => vec![None; n],
    };

    // Map each module to its SCC index and build the SCC condensation DAG over
    // the non-handled SCCs.
    let mut scc_of = vec![0usize; n];
    let mut skipped = vec![false; s_count];
    for (s, scc) in cyclic.sccs.iter().enumerate() {
        for &i in scc {
            scc_of[i] = s;
        }
        if scc.len() == 1 && handled_acyclic[scc[0]] {
            skipped[s] = true;
        }
    }

    let mut remaining_deps = vec![0usize; s_count];
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); s_count];
    for (s, scc) in cyclic.sccs.iter().enumerate() {
        if skipped[s] {
            continue;
        }
        let mut upstream: BTreeSet<usize> = BTreeSet::new();
        for &i in scc {
            for &d in &cyclic.graph.imports[i] {
                let u = scc_of[d];
                if u != s && !skipped[u] {
                    upstream.insert(u);
                }
            }
        }
        remaining_deps[s] = upstream.len();
        for u in upstream {
            dependents[u].push(s);
        }
    }

    // Critical-path weight (source bytes along longest remaining chain).
    let mut chain = vec![0usize; s_count];
    for s in (0..s_count).rev() {
        if skipped[s] {
            continue;
        }
        let own_bytes: usize = cyclic.sccs[s]
            .iter()
            .map(|&i| cyclic.graph.modules[i].src.len())
            .sum();
        let child_max = dependents[s].iter().map(|&d| chain[d]).max().unwrap_or(0);
        chain[s] = own_bytes + child_max;
    }

    let mut pending_total = 0usize;
    let mut ready_queue: Vec<usize> = Vec::new();
    let mut outcomes: Vec<Option<Vec<CyclicModuleEvent>>> = (0..s_count)
        .map(|s| {
            if skipped[s] {
                Some(Vec::new())
            } else {
                pending_total += 1;
                if remaining_deps[s] == 0 {
                    ready_queue.push(s);
                }
                None
            }
        })
        .collect();

    let mut next_emit = 0usize;
    let mut drain_canonical = |outcomes: &mut [Option<Vec<CyclicModuleEvent>>],
                               mod_failed: &mut [bool],
                               any_failed: &mut bool| {
        while next_emit < s_count && outcomes[next_emit].is_some() {
            let events = outcomes[next_emit].take().unwrap();
            for ev in events {
                let idx = ev.mod_idx;
                if on_module(ev) {
                    mod_failed[idx] = true;
                    *any_failed = true;
                }
            }
            next_emit += 1;
        }
    };
    drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);

    if pending_total == 0 {
        return CyclicSccRunSummary {
            modules_replayed,
            replayed_items,
            any_failed,
        };
    }

    let max_workers = opts.max_module_workers.max(1);
    let total_kw = elab.kernel_workers().max(1);
    let total_tw = elab.theorem_workers().max(1);
    let saved_review = elab.review_lints();
    let collect_timings = stats::collecting();

    // Declaration replay stops on its first failure. For a singleton target
    // the ordinary recovering checker can diagnose the remaining declarations
    // in a private copy of the pre-module world. Never install this copy or
    // use its result to turn a failed replay into a success.
    let failure = |i: usize, first: heather_elab::ElabError, prefix: Option<heather_elab::ParallelWorldFork>| {
        let m = &cyclic.graph.modules[i];
        if let Some(prefix) = prefix {
            let mut recovery = prefix.into_elaborator(1, 1, opts.review);
            recovery.set_lint_profile(lint_profiles[i]);
            let errors = recovery.check_module_source(&m.name, &m.src);
            if errors.len() > 1 && errors.iter().any(|err| err.render(&m.src) == first.render(&m.src)) {
                return CyclicModuleEvent { expected_refusals: 0, mod_idx: i, errors, warnings: recovery.take_warnings() };
            }
        }
        CyclicModuleEvent { expected_refusals: 0, mod_idx: i, errors: vec![first], warnings: Vec::new() }
    };
    let needs_recovery = |scc: &[usize]| scc.len() == 1 && opts.target_indices.contains(&scc[0]);

    let run_serial_scc = |elab: &mut Elaborator,
                          psi_index: &mut heather_cache::decl_cache::PsiHashIndex,
                          clean_identities: &mut Vec<Option<[u8; 32]>>,
                          modules_replayed: &mut usize,
                          replayed_items: &mut usize,
                          s: usize,
                          scc_review: bool,
                          scc_has_expectations: bool|
     -> (Vec<CyclicModuleEvent>, bool) {
        let scc = &cyclic.sccs[s];
        elab.set_review_lints(scc_review);
        let result = if let Some(dcache) = decl_cache.as_ref().filter(|_| !scc_has_expectations) {
            let specs: Vec<(&str, &str, LintProfile)> = scc
                .iter()
                .map(|&i| {
                    let m = &cyclic.graph.modules[i];
                    (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                })
                .collect();
            let upstream = psi_index.world_digest(elab);
            let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                &specs,
                &upstream,
                scc_review,
                opts.meaning_check,
            );
            let scc_id = heather_cache::decl_cache::SccId::compute(&specs);
            if !scc_review
                && let Some(bundle) = dcache.load_exact(exact_key, opts.freshness)
                && let Ok(per_mod_warns) =
                    heather_cache::decl_cache::replay_exact_scc(elab, &bundle, psi_index)
            {
                *modules_replayed += scc.len();
                let _ = save_cyclic_scc_clean_stamp(
                    dcache,
                    cyclic,
                    lint_profiles,
                    scc,
                    clean_identities,
                );
                let events = scc
                    .iter()
                    .enumerate()
                    .map(|(pos, &i)| CyclicModuleEvent {
                        expected_refusals: 0,
                        mod_idx: i,
                        errors: Vec::new(),
                        warnings: per_mod_warns.get(pos).cloned().unwrap_or_default(),
                    })
                    .collect();
                return (events, false);
            }
            let prev_bundle = if scc_review || opts.meaning_check {
                None
            } else {
                dcache.load_latest(scc_id, opts.freshness)
            };
            elab.reset_value_metrics();
            let prefix = needs_recovery(scc).then(|| elab.fork_world());
            let res = match &prev_bundle {
                Some(prev) => {
                    let mut prov = heather_cache::decl_cache::IncrementalDeclProvider::new(
                        prev, psi_index,
                    );
                    elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                }
                None => elab.elab_cyclic_modules_cached(&specs, None, true),
            };
            match res {
                Ok(outcome) => {
                    elab.take_omega_reports();
                    *replayed_items += outcome.replayed_items;
                    if !scc_review {
                        let _ = dcache.save(exact_key, scc_id, &outcome, elab, psi_index);
                    }
                    let scc_names: Vec<&str> = scc
                        .iter()
                        .map(|&i| cyclic.graph.modules[i].name.as_str())
                        .collect();
                    let _ = dcache.save_module_records(&outcome, &scc_names, elab, psi_index);
                    let _ = save_cyclic_scc_clean_stamp(
                        dcache,
                        cyclic,
                        lint_profiles,
                        scc,
                        clean_identities,
                    );
                    let events = scc
                        .iter()
                        .enumerate()
                        .map(|(pos, &i)| CyclicModuleEvent {
                            expected_refusals: 0,
                            mod_idx: i,
                            errors: Vec::new(),
                            warnings: outcome.warnings.get(pos).cloned().unwrap_or_default(),
                        })
                        .collect();
                    (events, false)
                }
                Err((fail_pos, err)) => {
                    elab.take_omega_reports();
                    elab.take_warnings();
                    (vec![failure(scc[fail_pos], err, prefix)], true)
                }
            }
        } else if scc.len() == 1 {
            let i = scc[0];
            let m = &cyclic.graph.modules[i];
            elab.set_lint_profile(lint_profiles[i]);
            elab.reset_value_metrics();
            let (errors, warnings) = if let Some(images) = refusal_cache.as_ref().filter(|_| scc_has_expectations) {
                let graph = refusal_graph.get_or_init(|| refusal_graph_digest(cyclic, lint_profiles));
                let deps = ModuleDependencyIdentity::new(vec![*graph, psi_index.world_digest(elab)]);
                let key = ModuleCacheKey::for_source(&m.name, &m.src, &deps, lint_profiles[i]);
                if let Ok(Some(loaded)) = images.load(key, elab.psi().clone(), m.src.len(), ImageFreshness::Exact)
                    && loaded.refusals > 0
                    && loaded.stale.is_none()
                    && loaded.delta.module() == m.name
                    && elab.replay_module_delta(&loaded.delta, &deps).is_ok()
                {
                    *modules_replayed += 1;
                    return (vec![CyclicModuleEvent {
                        mod_idx: i,
                        expected_refusals: loaded.refusals,
                        errors: Vec::new(),
                        warnings: loaded.warnings,
                    }], false);
                }
                let (delta, errors) = elab.check_module_delta_refusing(&m.name, &m.src, deps);
                elab.take_omega_reports();
                let warnings = elab.take_warnings();
                let verdict = crate::expect::judge(&m.src, errors.clone());
                if verdict.errors.is_empty() && verdict.matched > 0 {
                    let _ = images.publish_refused(
                        key, &delta, &warnings, SemanticsIdentity::current(), None, verdict.matched,
                    );
                }
                (errors, warnings)
            } else {
                let errors = elab.check_module_source(&m.name, &m.src);
                elab.take_omega_reports();
                (errors, elab.take_warnings())
            };
            let had_err = !errors.is_empty();
            (
                vec![CyclicModuleEvent {
                    expected_refusals: 0,
                    mod_idx: i,
                    errors,
                    warnings,
                }],
                had_err,
            )
        } else {
            let specs: Vec<(&str, &str, LintProfile)> = scc
                .iter()
                .map(|&i| {
                    let m = &cyclic.graph.modules[i];
                    (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                })
                .collect();
            elab.reset_value_metrics();
            match elab.elab_cyclic_modules_with_profiles(&specs) {
                Ok(per_mod_warns) => {
                    elab.take_omega_reports();
                    let events = scc
                        .iter()
                        .enumerate()
                        .map(|(pos, &i)| CyclicModuleEvent {
                            expected_refusals: 0,
                            mod_idx: i,
                            errors: Vec::new(),
                            warnings: per_mod_warns.get(pos).cloned().unwrap_or_default(),
                        })
                        .collect();
                    (events, false)
                }
                Err((fail_pos, err)) => {
                    elab.take_omega_reports();
                    elab.take_warnings();
                    let fail_idx = scc[fail_pos];
                    (
                        vec![CyclicModuleEvent {
                            expected_refusals: 0,
                            mod_idx: fail_idx,
                            errors: vec![err],
                            warnings: Vec::new(),
                        }],
                        true,
                    )
                }
            }
        };
        elab.set_review_lints(saved_review);
        result
    };

    let mut total_done = 0usize;
    let mut in_flight = 0usize;

    std::thread::scope(|scope| {
        let (tx, rx) =
            std::sync::mpsc::channel::<Result<CompletedSccWork, (usize, Box<dyn std::any::Any + Send>)>>();

        while total_done < pending_total {
            while in_flight < max_workers && !ready_queue.is_empty() {
                let pick_pos = if ready_queue.len() >= 2 {
                    ready_queue
                        .iter()
                        .enumerate()
                        .max_by_key(|&(_, &s)| (chain[s], std::cmp::Reverse(s)))
                        .map(|(pos, _)| pos)
                        .unwrap_or(0)
                } else {
                    0
                };
                let s = ready_queue.swap_remove(pick_pos);
                let scc = &cyclic.sccs[s];
                let blocked = scc.iter().any(|&i| {
                    cyclic.graph.imports[i]
                        .iter()
                        .any(|&d| !scc.contains(&d) && mod_failed[d])
                });
                let rejected = opts.failed_target.as_ref().filter(|(i, _)| scc.as_slice() == [*i]);
                if blocked || rejected.is_some() {
                    for &i in scc {
                        mod_failed[i] = true;
                    }
                    any_failed = true;
                    outcomes[s] = Some(match rejected {
                        Some((i, err)) => vec![failure(*i, err.clone(), (!blocked).then(|| elab.fork_world()))],
                        None => Vec::new(),
                    });
                    total_done += 1;
                    for &dep in &dependents[s] {
                        remaining_deps[dep] -= 1;
                        if remaining_deps[dep] == 0 {
                            ready_queue.push(dep);
                        }
                    }
                    drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);
                    continue;
                }

                let scc_has_target = scc.iter().any(|&i| opts.target_indices.contains(&i));
                let scc_review = opts.review && (opts.all_warnings || scc_has_target);
                let scc_has_expectations = opts.expectations
                    && scc
                        .iter()
                        .any(|&i| crate::expect::count(&cyclic.graph.modules[i].src) > 0);

                // Fast path 1: exact `.hscc` cache hit on main thread (zero spawn).
                if let Some(dcache) = decl_cache.as_ref().filter(|_| !scc_has_expectations && !scc_review) {
                    let specs: Vec<(&str, &str, LintProfile)> = scc
                        .iter()
                        .map(|&i| {
                            let m = &cyclic.graph.modules[i];
                            (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                        })
                        .collect();
                    let upstream = psi_index.world_digest(elab);
                    let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                        &specs,
                        &upstream,
                        false,
                        opts.meaning_check,
                    );
                    if let Some(bundle) = dcache.load_exact(exact_key, opts.freshness)
                        && let Ok(per_mod_warns) = heather_cache::decl_cache::replay_exact_scc(
                            elab,
                            &bundle,
                            &mut psi_index,
                        )
                    {
                        modules_replayed += scc.len();
                        let _ = save_cyclic_scc_clean_stamp(
                            dcache,
                            cyclic,
                            lint_profiles,
                            scc,
                            &mut clean_identities,
                        );
                        let events = scc
                            .iter()
                            .enumerate()
                            .map(|(pos, &i)| CyclicModuleEvent {
                                expected_refusals: 0,
                                mod_idx: i,
                                errors: Vec::new(),
                                warnings: per_mod_warns.get(pos).cloned().unwrap_or_default(),
                            })
                            .collect();
                        outcomes[s] = Some(events);
                        total_done += 1;
                        for &dep in &dependents[s] {
                            remaining_deps[dep] -= 1;
                            if remaining_deps[dep] == 0 {
                                ready_queue.push(dep);
                            }
                        }
                        drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);
                        continue;
                    }
                }

                // Fast path 2: run serially when single-threaded, uncached,
                // expectation-probing, or this is the sole ready SCC with nothing
                // else in flight (so it gets the full worker budget with zero
                // thread-spawn or prefix-replay overhead).
                let run_parallel = max_workers > 1
                    && decl_cache.is_some()
                    && !scc_has_expectations
                    && (in_flight > 0 || !ready_queue.is_empty());
                if !run_parallel {
                    let (events, had_err) = run_serial_scc(
                        elab,
                        &mut psi_index,
                        &mut clean_identities,
                        &mut modules_replayed,
                        &mut replayed_items,
                        s,
                        scc_review,
                        scc_has_expectations,
                    );
                    if had_err && !scc_has_expectations {
                        for &i in scc {
                            mod_failed[i] = true;
                        }
                        any_failed = true;
                    }
                    outcomes[s] = Some(events);
                    total_done += 1;
                    if scc_has_expectations {
                        // Drain immediately so expectation judging settles `mod_failed`
                        // before downstream SCCs are scheduled.
                        drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);
                    }
                    for &dep in &dependents[s] {
                        remaining_deps[dep] -= 1;
                        if remaining_deps[dep] == 0 {
                            ready_queue.push(dep);
                        }
                    }
                    drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);
                    continue;
                }

                // Parallel wave dispatch: fork committed world in O(1) and run SCC on a worker.
                let wave = (in_flight + ready_queue.len() + 1).min(max_workers);
                let worker_kw = (total_kw / wave).max(1);
                let worker_tw = (total_tw / wave).max(1);
                let fork = elab.fork_world();
                let base_psi_len = fork.base_psi_len();
                let dcache = decl_cache.as_ref().expect("checked");
                let specs_owned: Vec<(String, String, LintProfile)> = scc
                    .iter()
                    .map(|&i| {
                        let m = &cyclic.graph.modules[i];
                        (m.name.clone(), m.src.clone(), lint_profiles[i])
                    })
                    .collect();
                let specs_ref: Vec<(&str, &str, LintProfile)> = specs_owned
                    .iter()
                    .map(|(n, src, lp)| (n.as_str(), src.as_str(), *lp))
                    .collect();
                let scc_id = heather_cache::decl_cache::SccId::compute(&specs_ref);
                let prev_bundle = if scc_review || opts.meaning_check {
                    None
                } else {
                    dcache.load_latest(scc_id, opts.freshness)
                };
                let tx_w = tx.clone();
                in_flight += 1;
                let _ = std::thread::Builder::new()
                    .name(format!("heather-scc-{s}"))
                    .stack_size(32 * 1024 * 1024)
                    .spawn_scoped(scope, move || {
                        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                            let mark = stats::collect_worker_start(collect_timings);
                            let mut w_elab = fork.into_elaborator(worker_kw, worker_tw, scc_review);
                            let specs: Vec<(&str, &str, LintProfile)> = specs_owned
                                .iter()
                                .map(|(n, src, lp)| (n.as_str(), src.as_str(), *lp))
                                .collect();
                            let result = match &prev_bundle {
                                Some(prev) => {
                                    let mut w_psi = heather_cache::decl_cache::PsiHashIndex::new();
                                    let mut prov =
                                        heather_cache::decl_cache::IncrementalDeclProvider::new(
                                            prev,
                                            &mut w_psi,
                                        );
                                    w_elab.elab_cyclic_modules_cached(&specs, Some(&mut prov), true)
                                }
                                None => w_elab.elab_cyclic_modules_cached(&specs, None, true),
                            };
                            let w_stats = stats::collect_worker_finish(mark);
                            CompletedSccWork {
                                scc_idx: s,
                                base_psi_len,
                                scc_review,
                                scc_id,
                                result,
                                stats: w_stats,
                            }
                        }));
                        let _ = tx_w.send(res.map_err(|p| (s, p)));
                    });
            }

            if in_flight > 0 {
                let completed = match rx.recv() {
                    Ok(Ok(c)) => c,
                    Ok(Err((_, payload))) => std::panic::resume_unwind(payload),
                    Err(_) => break,
                };
                in_flight -= 1;
                stats::merge_worker(completed.stats);
                let s = completed.scc_idx;
                let scc = &cyclic.sccs[s];
                match completed.result {
                    Ok(outcome) => {
                        let dcache = decl_cache.as_ref().expect("checked");
                        let specs: Vec<(&str, &str, LintProfile)> = scc
                            .iter()
                            .map(|&i| {
                                let m = &cyclic.graph.modules[i];
                                (m.name.as_str(), m.src.as_str(), lint_profiles[i])
                            })
                            .collect();
                        let upstream = psi_index.world_digest(elab);
                        let exact_key = heather_cache::decl_cache::SccCacheKey::compute(
                            &specs,
                            &upstream,
                            completed.scc_review,
                            opts.meaning_check,
                        );
                        match elab.replay_scc_from_prefix(completed.base_psi_len, &outcome) {
                            Ok(relocated_records) => {
                                let mut relocated = outcome;
                                relocated.records = relocated_records;
                                replayed_items += relocated.replayed_items;
                                if !completed.scc_review {
                                    let _ = dcache.save(
                                        exact_key,
                                        completed.scc_id,
                                        &relocated,
                                        elab,
                                        &mut psi_index,
                                    );
                                }
                                let scc_names: Vec<&str> = scc
                                    .iter()
                                    .map(|&i| cyclic.graph.modules[i].name.as_str())
                                    .collect();
                                let _ = dcache.save_module_records(
                                    &relocated,
                                    &scc_names,
                                    elab,
                                    &mut psi_index,
                                );
                                let _ = save_cyclic_scc_clean_stamp(
                                    dcache,
                                    cyclic,
                                    lint_profiles,
                                    scc,
                                    &mut clean_identities,
                                );
                                let events = scc
                                    .iter()
                                    .enumerate()
                                    .map(|(pos, &i)| CyclicModuleEvent {
                                        expected_refusals: 0,
                                        mod_idx: i,
                                        errors: Vec::new(),
                                        warnings: relocated
                                            .warnings
                                            .get(pos)
                                            .cloned()
                                            .unwrap_or_default(),
                                    })
                                    .collect();
                                outcomes[s] = Some(events);
                            }
                            Err(_) => {
                                // Defensive fallback: re-elaborate serially on main `elab`.
                                let (events, had_err) = run_serial_scc(
                                    elab,
                                    &mut psi_index,
                                    &mut clean_identities,
                                    &mut modules_replayed,
                                    &mut replayed_items,
                                    s,
                                    completed.scc_review,
                                    false,
                                );
                                if had_err {
                                    for &i in scc {
                                        mod_failed[i] = true;
                                    }
                                    any_failed = true;
                                }
                                outcomes[s] = Some(events);
                            }
                        }
                    }
                    Err((fail_pos, err)) => {
                        let fail_idx = scc[fail_pos];
                        for &i in scc {
                            mod_failed[i] = true;
                        }
                        any_failed = true;
                        let prefix = needs_recovery(scc).then(|| elab.fork_world());
                        outcomes[s] = Some(vec![failure(fail_idx, err, prefix)]);
                    }
                }
                total_done += 1;
                for &dep in &dependents[s] {
                    remaining_deps[dep] -= 1;
                    if remaining_deps[dep] == 0 {
                        ready_queue.push(dep);
                    }
                }
                drain_canonical(&mut outcomes, &mut mod_failed, &mut any_failed);
            }
        }
    });

    elab.set_review_lints(saved_review);
    CyclicSccRunSummary {
        modules_replayed,
        replayed_items,
        any_failed,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_members_of_imported_generators_prefer_whole_module_replay() {
        let m = Module { name: "lib".into(), path: "lib.hthr".into(),
            src: "runtime fn f(n: Nat) -> Nat { n } fn g() -> Nat { 0 }".into() };
        let generated = |src| uses_generated_member(src, std::iter::once(&m));
        assert!(generated("fn a() -> Nat { lib::f::code }"));
        assert!(!generated("fn a() -> Nat { lib::g::code }"));
        assert!(!generated("fn a() -> Nat { other::f::code }"));
        assert!(!generated("fn a() -> Nat { lib::f(1) } // lib::f::code"));
    }

    #[test]
    fn measured_generators_load_their_unfolding_companions_together() {
        let src = "runtime fn f(n: Nat) -> Nat decreases n { n }";
        assert!(heather_syntax::parse_file(src).is_ok());
        assert!(cyclic_demand_options(src).is_none());
        assert!(cyclic_demand_options("runtime fn f(n: Nat) -> Nat { n }").is_some());
        assert!(cyclic_demand_options("fn f(n: Nat) -> Nat decreases n { n }").is_some());
    }

    #[test]
    fn proof_edits_require_one_unchanged_statement_and_identical_surroundings() {
        let old = "theorem a(): 1 = 1 { refl }\ntheorem b(): 2 = 2 { refl }";
        let new = old.replacen("refl", "sym(sym(refl))", 1);
        assert_eq!(single_proof_edit(old, &new), Some((0, 10)));
        assert_eq!(single_proof_edit(&new, old), Some((0, -10)));
        for other in [
            old.to_owned(),
            old.replace("refl", "sym(sym(refl))"),
            new.replace("1 = 1", "2 = 2"),
            new.replace("theorem b", "private theorem b"),
            new.replace("theorem a", "fn a"),
            new.replace("refl", "refl } fn added() -> Nat { 1"),
            new.replace("refl", "{"),
        ] {
            assert_eq!(single_proof_edit(old, &other), None, "{other}");
        }
    }

    fn dummy_hot_module(state: Option<Arc<SemanticImage>>, tick: u64) -> HotModule {
        HotModule {
            len: 1,
            identity: [0u8; 32],
            content: None,
            opened_deps_count: 0,
            dep_keys: None,
            verified_in_process: true,
            hmi_stamp: None,
            registry: None,
            digest: None,
            hashes: None,
            delta: None,
            state: state.clone(),
            world_record: None,
            warnings: Vec::new(),
            expected_refusals: 0,
            last_used: tick,
            state_used: if state.is_some() { tick } else { 0 },
        }
    }

    #[test]
    fn hot_cache_caps_retained_worlds_without_evicting_module_entries() {
        let elab = Elaborator::with_prelude().expect("prelude");
        let img = Arc::new(elab.semantic_image());
        let mut cache = HotCache::new();
        let total = cache.max_states + 6;
        let mut keys = Vec::new();
        for i in 0..total {
            let key = ModuleCacheKey::for_source(
                &format!("m{i}"),
                &format!("fn f{i}() -> Nat {{ {i} }}"),
                &ModuleDependencyIdentity::new(Vec::new()),
                LintProfile::default(),
            );
            let hk = HotKey {
                key,
                review_lints: false,
                meaning_check: false,
                expectations: false,
            };
            keys.push(hk);
            cache.tick = (i + 1) as u64;
            cache.modules.insert(hk, dummy_hot_module(Some(Arc::clone(&img)), cache.tick));
        }
        cache.evict_if_needed();
        // Every lightweight module entry remains resident for whole-module hits.
        assert_eq!(cache.len(), total);
        // Cumulative SemanticImage worlds are strictly capped at max_states.
        assert_eq!(cache.states_len(), cache.max_states);
        // Oldest worlds were dropped; newest worlds survived.
        for k in &keys[..6] {
            assert!(cache.modules[k].state.is_none());
        }
        for k in &keys[6..] {
            assert!(cache.modules[k].state.is_some());
        }

        // Merging an older snapshot back must not resurrect evicted worlds past
        // max_states or scramble recency of newer entries.
        let mut stale_other = HotCache::new();
        stale_other.tick = 1;
        stale_other.modules.insert(keys[0], dummy_hot_module(Some(Arc::clone(&img)), 1));
        cache.merge_from(stale_other);
        assert_eq!(cache.states_len(), cache.max_states);
        assert!(cache.modules[&keys[0]].state.is_none());
        assert!(cache.modules[keys.last().unwrap()].state.is_some());
    }
}
