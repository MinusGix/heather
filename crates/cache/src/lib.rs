//! The declaration cache: content-addressed, kernel-gate-skipping, rung 1.
//!
//! Design: `docs/infrastructure/cache-v1-design.md`. Architecture and everything not in v1:
//! `issues/parallel-checking-and-caching.md`.
//!
//! What it does, in one sentence: it watches the two kernel-gate sites through
//! `heather_elab::gate`, gives every declaration a hash of its elaborated form
//! with global references replaced by the hashes of their referents, and lets
//! the elaborator skip the gate for hashes a previous run recorded as
//! accepted.
//!
//! What it does **not** do is skip parsing or elaboration; a warm run pays
//! those in full (`docs/infrastructure/cache-v1-design.md` §1). And it lives above the
//! kernel, never inside it: the kernel stays at zero dependencies and knows
//! nothing about any of this.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use heather_elab::gate::{GateItem, KernelGate};
use heather_kernel::term::GlobalCtx;

pub mod decl_cache;
pub mod merkle;
pub mod module_image;
pub mod sha256;
pub mod store;

use merkle::{Hash, PrefixSlot};
use store::Store;

/// A fingerprint of the kernel, verdict gate and Merkle key computation,
/// computed by `build.rs` and compiled in.
///
/// This is v1's **kernel-semantics fingerprint** (`docs/infrastructure/cache-v1-design.md`
/// §6). It is deliberately conservative — a comment in the kernel invalidates
/// every entry — because erring that way is free and the other way is a
/// wrongly accepted proof, and because deriving it from the build makes
/// "a changed kernel invalidates loudly" a property of the build rather than
/// of someone remembering to bump a constant.
///
/// What it should become: a fingerprint of the kernel's *semantics* — the
/// conversion rules, the strip discipline, the layer table — so a pure
/// performance round does not invalidate a corpus. Same distinction as the
/// issue's "decisions, not steps" trace rule, and it should end up being the
/// same value.
pub const KERNEL_SEMANTICS: &str = env!("HEATHER_KERNEL_SEMANTICS");

/// Conservative build-derived identity for the parser, elaborator, image
/// schema producer, and kernel used by persistent semantic module images.
pub const ELABORATOR_SEMANTICS: &str = env!("HEATHER_ELABORATOR_SEMANTICS");

/// The per-repository cache directory, relative to the working directory.
pub const DEFAULT_DIR: &str = ".heather/cache";

/// Names a directory to hold every cache this checkout's tools and suites
/// keep, in place of their defaults. For several checkouts of one repository
/// (git worktrees, one per agent) that should share what they can: every
/// store below is content-addressed, and every replay is kernel-rechecked or
/// vouched for under the reader's own kernel (`docs/infrastructure/cache-v1-design.md`), so a
/// shared store can cost a miss but never a wrong answer. A relative value is
/// taken from the repository root (from the working directory for
/// [`default_dir`]); set it absolute.
pub const CACHE_DIR_ENV: &str = "HEATHER_CACHE_DIR";

/// The stores the suites and gates share, by name beneath [`store_root`].
pub const SEMANTIC_TEST_IMAGES: &str = "semantic-test-images";
pub const CLI_CHECK_IMAGES: &str = "cli-check-images";
pub const DECL_CACHE: &str = "decl-cache";

fn cache_dir_env() -> Option<PathBuf> {
    std::env::var_os(CACHE_DIR_ENV).filter(|d| !d.is_empty()).map(PathBuf::from)
}

/// Where the suites' and gates' stores live: `$HEATHER_CACHE_DIR`, else the
/// checkout's `target/`. Independent of `CARGO_TARGET_DIR`, which moves
/// Cargo's build and not these.
pub fn store_root(repo_root: &Path) -> PathBuf {
    match cache_dir_env() {
        Some(dir) => repo_root.join(dir),
        None => repo_root.join("target"),
    }
}

/// One named store beneath [`store_root`] ([`SEMANTIC_TEST_IMAGES`] and the rest).
pub fn shared_store(repo_root: &Path, name: &str) -> PathBuf {
    store_root(repo_root).join(name)
}

/// The unified per-user cache directory across projects and Heather versions:
/// `$XDG_CACHE_HOME/heather`, else `$HOME/.cache/heather`.
pub fn user_cache_dir() -> Option<PathBuf> {
    if let Some(xdg) = std::env::var_os("XDG_CACHE_HOME").filter(|d| !d.is_empty()) {
        let p = PathBuf::from(xdg);
        if p.is_absolute() {
            return Some(p.join("heather"));
        }
    }
    let home = std::env::var_os("HOME").filter(|d| !d.is_empty())?;
    Some(PathBuf::from(home).join(".cache").join("heather"))
}

/// Where [`default_dir`] came from, for `heather env`.
pub fn default_dir_source() -> &'static str {
    if cache_dir_env().is_some() {
        CACHE_DIR_ENV
    } else if std::env::var_os("XDG_CACHE_HOME").is_some_and(|d| !d.is_empty() && Path::new(&d).is_absolute()) {
        "XDG_CACHE_HOME"
    } else if std::env::var_os("HOME").is_some_and(|d| !d.is_empty()) {
        "HOME/.cache/heather"
    } else {
        "default: .heather/cache"
    }
}

static READONLY_DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
static PRIMARY_HITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static READONLY_HITS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

/// Reset per-target hit-source counters (primary writable cache vs read-only
/// shipped toolchain cache).
pub fn reset_hit_sources() {
    PRIMARY_HITS.store(0, std::sync::atomic::Ordering::Relaxed);
    READONLY_HITS.store(0, std::sync::atomic::Ordering::Relaxed);
}

/// Record a cache hit served by the writable primary cache.
pub fn record_primary_hit() {
    PRIMARY_HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// Record a cache hit served by the read-only shipped toolchain cache.
pub fn record_readonly_hit() {
    READONLY_HITS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
}

/// Returns `(primary_hits, readonly_hits)` since the last
/// [`reset_hit_sources`] call.
pub fn hit_sources() -> (u64, u64) {
    (
        PRIMARY_HITS.load(std::sync::atomic::Ordering::Relaxed),
        READONLY_HITS.load(std::sync::atomic::Ordering::Relaxed),
    )
}

/// Configure a process-wide read-only fallback cache directory (such as a
/// shipped `<exe>/../share/heather/cache`). Consulted on reads by
/// [`module_image::ModuleImageCache`], [`decl_cache::DeclRecordCache`], and
/// [`Cache::open_with_fallback`]; never written to.
pub fn set_readonly_dir(dir: PathBuf) {
    let _ = READONLY_DIR.set(dir);
}

/// The configured process-wide read-only fallback cache directory, if any.
pub fn readonly_dir() -> Option<PathBuf> {
    READONLY_DIR.get().cloned()
}

/// `heather check --cache`'s (and default project `check`'s) directory when no
/// `--cache-dir` names one: `$HEATHER_CACHE_DIR/check`, else the unified
/// per-user cache (`$XDG_CACHE_HOME/heather` or `$HOME/.cache/heather`), else
/// [`DEFAULT_DIR`].
pub fn default_dir() -> PathBuf {
    match cache_dir_env() {
        Some(dir) => dir.join("check"),
        None => user_cache_dir().unwrap_or_else(|| PathBuf::from(DEFAULT_DIR)),
    }
}

/// What a run did, for the output line that keeps trust visible.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct Counts {
    /// Declarations the kernel actually gated.
    pub checked: usize,
    /// Declarations admitted on the cache's word alone.
    pub hits: usize,
    /// Full identity computations — the interface walk plus the check-key
    /// walk of one declaration. `admits` and `accepted` ask about the same
    /// declaration, so on a run that gates N declarations this is N, not 2N;
    /// it was 2N until 2026-09-17 (`issues/merkle-walk-cold-share.md`).
    pub hashed: usize,
    /// Body-less declarations whose statement image replay re-checked
    /// ([`KernelGate::admits_statement`] said no).
    pub statements_checked: usize,
    /// Body-less declarations whose statement a stored verdict vouched for.
    pub statement_hits: usize,
    /// Module replays a stored verdict about the whole replay vouched for
    /// ([`KernelGate::admits_replay`]): their declarations were neither
    /// checked nor asked about one by one.
    pub replay_hits: usize,
}

impl Counts {
    pub fn since(&self, earlier: &Counts) -> Counts {
        Counts {
            checked: self.checked - earlier.checked,
            hits: self.hits - earlier.hits,
            hashed: self.hashed - earlier.hashed,
            statements_checked: self.statements_checked - earlier.statements_checked,
            statement_hits: self.statement_hits - earlier.statement_hits,
            replay_hits: self.replay_hits - earlier.replay_hits,
        }
    }
}

/// The name a statement verdict is stored under. Names are metadata
/// (`docs/infrastructure/cache-v1-design.md` §8) and replay has none to give.
pub const STATEMENT_ENTRY: &str = "<statement>";
/// The name column of a whole-replay verdict ([`KernelGate::replay_accepted`]).
pub const REPLAY_ENTRY: &str = "<replay>";

struct Shared {
    store: Store,
    counts: Counts,
    /// Cross-run and cross-worker cache of pure (assumption-free) Ψ interface-hash
    /// prefixes, keyed by `GlobalMark`. Lets resident edits and parallel workers
    /// recover materialized dependency binding hashes in O(chunks) via lineage IDs
    /// instead of re-walking the Merkle DAG from binding 0.
    worlds: Vec<(heather_kernel::term::GlobalMark, Arc<Vec<PrefixSlot>>)>,
}

/// How many shared assumption-free Ψ prefixes `Shared::worlds` retains.
/// Each entry holds a lightweight `GlobalMark` (chunk/slot IDs only, no
/// `GlobalBinding` retention) plus its `Vec<PrefixSlot>` prefix, bounded
/// with LRU promotion.
const SHARED_WORLDS: usize = 12;

#[derive(Default)]
struct PrefixState {
    /// Lazily-materialized interface hash per Ψ binding, in binding order.
    prefix: Vec<PrefixSlot>,
    /// True once `assumption()` has recorded an assumption-domain hash in `prefix`;
    /// such worlds are never published to `Shared::worlds`.
    has_assumptions: bool,
    /// The interface hash computed for the item currently at the gate, with
    /// the binding it describes and the index it will land at. Lets `sync`
    /// reuse it instead of re-rendering the binding a third time, but only
    /// when the binding that actually landed matches (`==`), so a failed
    /// attempt that rolls back and lands a different body never inherits a
    /// stale interface hash.
    pending: Option<(usize, heather_kernel::term::GlobalBinding, Option<Hash>)>,
    /// The interface hash [`KernelGate::admits_statement`] computed, with the
    /// binding it describes and the index it was asked at. Image replay asks
    /// before it pushes the binding, so `sync` would otherwise render every
    /// replayed statement twice. Unlike `pending` it is used only when the
    /// binding that landed is that binding (`==`, which is pointer equality
    /// for a replayed binding's shared children): a replay that fails after
    /// asking lands something else at that index, and must not inherit it.
    statement: Option<(usize, heather_kernel::term::GlobalBinding, Option<Hash>)>,
    /// The Ψ whose first `prefix.len()` bindings `prefix` describes. An
    /// elaborator and its forks share one gate and ask about different Ψs
    /// in turn (`write-elf` reads its program on forks, then checks the
    /// certificate on the parent), so `sync` keeps only as much of `prefix`
    /// as the asking Ψ has in common with this one. `None` with an empty
    /// prefix.
    mark: Option<heather_kernel::term::GlobalMark>,
    /// The open questions: identities computed by [`PrefixState::identify`] for
    /// declarations `admits` has been asked about and `accepted` has not yet
    /// answered. Each bucket at n belongs to the first n bindings of
    /// `mark`; changing that prefix invalidates the bucket.
    open: BTreeMap<usize, Vec<OpenQuestion>>,
    /// Prefixes of other Ψs this gate was asked about lately, most recent
    /// last, each with the mark of the Ψ it describes in full.
    worlds: Vec<(heather_kernel::term::GlobalMark, Vec<PrefixSlot>)>,
    /// Cross-declaration Merkle node-digest memo for the current `prefix`;
    /// cleared whenever `prefix` is truncated, replaced, or switched.
    digests: merkle::DigestMemo,
    /// Count of lazily materialized slots since the last publish to `Shared::worlds`.
    newly_materialized: usize,
}

/// How many other Ψs' prefixes [`PrefixState::worlds`] keeps.
const KEPT_WORLDS: usize = 8;

struct OpenQuestion {
    withheld: Option<heather_kernel::rc::Rc<heather_kernel::term::Withheld>>,
    name: String,
    opaque: bool,
    lands_in_psi: bool,
    layer: heather_kernel::layer::Layer,
    level: heather_kernel::level::Level,
    ctx: heather_kernel::term::LocalCtx,
    ty: heather_kernel::term::Type,
    body: heather_kernel::term::Term,
    answer: Option<(Hash, Hash)>,
}

/// The gate oracle. Install with `Elaborator::set_gate`; share one across
/// every root of a run so that a declaration checked for one file is not
/// re-checked for the next.
pub struct Cache {
    shared: Arc<Mutex<Shared>>,
    local: Mutex<PrefixState>,
}

impl Cache {
    /// Open the cache at `dir`. Returns the cache and, when an existing file
    /// had to be thrown away, the reason — which the caller is expected to
    /// print (`store::Rejected::message`).
    pub fn open(dir: PathBuf) -> (Cache, Option<store::Rejected>) {
        Self::open_with_fallback(dir, None)
    }

    /// Open a writable cache at `dir`, optionally consulting a read-only
    /// shipped toolchain cache (`<exe>/../share/heather/cache`) for
    /// matching-kernel verdict keys. Never writes to `readonly`.
    pub fn open_with_fallback(dir: PathBuf, readonly: Option<PathBuf>) -> (Cache, Option<store::Rejected>) {
        let (mut store, why) = match Store::load(dir.clone(), KERNEL_SEMANTICS) {
            Ok(s) => (s, None),
            Err((s, r)) => (s, Some(r)),
        };
        if let Some(ro) = readonly
            && ro != dir
            && ro.is_dir()
        {
            store.add_readonly_from(&ro, KERNEL_SEMANTICS);
        }
        (Cache::over(store), why)
    }

    /// A cache for one process: nothing loaded, nothing behind it, and
    /// [`Cache::save`] writes nothing. The verdicts it holds are the ones
    /// this process's own kernel gave, so every declaration still faces the
    /// kernel once; what it vouches for is the same binding met again, which
    /// is what loading a module into another module's world is
    /// (`docs/infrastructure/module-dag-design.md` §6). A command run without a cache
    /// directory installs one, so that it asks the kernel what a cold run
    /// over an empty directory asks
    /// (`issues/cacheless-run-rechecks-loaded-modules.md`).
    pub fn in_process() -> Cache {
        Cache::over(Store::empty(PathBuf::new()))
    }

    /// A cache with no file behind it: for tests, and for a run that wants the
    /// hashing without the persistence.
    pub fn over(store: Store) -> Cache {
        Cache {
            shared: Arc::new(Mutex::new(Shared {
                store,
                counts: Counts::default(),
                worlds: Vec::new(),
            })),
            local: Mutex::new(PrefixState::default()),
        }
    }

    pub fn counts(&self) -> Counts {
        self.shared.lock().unwrap().counts
    }

    pub fn entries(&self) -> usize {
        self.shared.lock().unwrap().store.len()
    }

    /// Write the file back if anything was added, or if this kernel's
    /// section is due a fresh last-used stamp (`store::REFRESH_SECS`): other
    /// kernels sharing the store evict by that stamp.
    pub fn save(&self) -> std::io::Result<()> {
        let mut shared = self.shared.lock().unwrap();
        if shared.store.dir.as_os_str().is_empty() {
            // `Cache::in_process`: there is no directory to write to.
            return Ok(());
        }
        let now = store::now_secs();
        if shared.store.wants_save(now) {
            shared.store.save_at(KERNEL_SEMANTICS, now)?;
            shared.store.mark_saved(now);
        }
        Ok(())
    }

    /// The interface hashes this cache has computed, in Ψ order. Test-facing:
    /// it is how the statement-vs-proof tests observe what moved.
    pub fn interface_hashes(&self) -> Vec<Option<Hash>> {
        self.local.lock().unwrap().prefix.iter().map(|s| s.to_option()).collect()
    }

    /// Every check key recorded, in sorted order. Test-facing, same reason.
    pub fn keys(&self) -> Vec<String> {
        self.shared.lock().unwrap().store.all_keys().iter().map(sha256::hex).collect()
    }

    /// Recorded entries by name: `name → (check key, interface hash)`.
    ///
    /// Test-facing. Names are metadata and identity is the key
    /// (`docs/infrastructure/cache-v1-design.md` §8) — this exists so a test can ask "did
    /// *that* declaration's key move", which is how the red-green rule is
    /// observed at all.
    pub fn recorded(&self) -> std::collections::BTreeMap<String, (String, String)> {
        self.shared
            .lock()
            .unwrap()
            .store
            .recorded_entries(KERNEL_SEMANTICS)
            .iter()
            .map(|(k, e)| (e.name.to_string(), (sha256::hex(k), sha256::hex(&e.iface))))
            .collect()
    }

    /// Fork a fresh per-request handle sharing the same backing verdict store
    /// and shared world-prefix table, with an isolated [`PrefixState`].
    pub fn fork(&self) -> Cache {
        Cache {
            shared: Arc::clone(&self.shared),
            local: Mutex::new(PrefixState::default()),
        }
    }

    /// Merge newly appended journal verdicts from disk into this shared store
    /// without re-reading the base file or clearing `Shared::worlds`.
    pub fn refresh_journal(&self) {
        let dir = self.shared.lock().unwrap().store.dir.clone();
        if dir.as_os_str().is_empty() {
            return;
        }
        let (extra, extra_used) = Store::load_journal_entries(&dir, KERNEL_SEMANTICS);
        if extra.is_empty() && extra_used.is_none() {
            return;
        }
        let mut shared = self.shared.lock().unwrap();
        for (k, e) in extra {
            shared.store.entries.entry(k).or_insert(e);
        }
        shared.store.used = shared.store.used.max(extra_used);
    }

    /// Merge entries from a freshly loaded [`Store`] into this shared store
    /// while preserving existing in-memory verdicts and `Shared::worlds`.
    pub fn merge_store(&self, other: Store) {
        let mut shared = self.shared.lock().unwrap();
        shared.store.merge_from(other);
    }

    /// Start a new elaboration against this cache.
    pub fn begin_run(&self) {
        let mut local = self.local.lock().unwrap();
        local.prefix.clear();
        local.has_assumptions = false;
        local.pending = None;
        local.statement = None;
        local.mark = None;
        local.open.clear();
        local.worlds.clear();
        local.digests.clear();
        local.newly_materialized = 0;
    }
}

/// Whether Ψ is committed bindings alone. Only such a world has keys: a
/// question asked under global variables is answered by the kernel every
/// time (fail closed, like an unhashable reference).
fn is_signature(psi: &GlobalCtx) -> bool {
    psi.consts() == psi.bindings.len()
}

impl PrefixState {
    /// Bring `prefix` up to Ψ's length.
    ///
    /// Bindings normally arrive one at a time through the gate, but not all of
    /// them do — the prelude is elaborated before any gate can be installed —
    /// so this absorbs whatever it finds rather than assuming. That is also
    /// what makes the cache's view of Ψ correct for a caller that pushes
    /// bindings of its own.
    fn sync(&mut self, psi: &GlobalCtx, shared: &Mutex<Shared>) {
        // Keep the hashes of the bindings this Ψ shares with the one the
        // prefix was built along, and only those: hashing against a stale
        // prefix would produce keys that mean nothing. Until 2026-10-29 a
        // shorter Ψ cleared the prefix and a longer one was trusted unread,
        // so each switch between an elaborator and its forks re-hashed the
        // whole world (seconds per `write-elf`, on its first probe
        // declaration and its certificate,
        // `issues/native-process-fixed-cost.md`), and a fork that had grown
        // past a sibling's bindings without asking would have hashed against
        // the sibling's.
        let mut common = match &self.mark {
            Some(mark) => psi.bindings.common_shared_prefix(mark).min(self.prefix.len()),
            None => 0,
        };
        if common < self.prefix.len() {
            // Discard work against the previous Ψ *before* looking up a
            // longer saved prefix. A perfect hit for the incoming Ψ does
            // not make the outgoing Ψ's open questions valid there.
            self.open.split_off(&(common + 1));
            self.pending = None;
            self.statement = None;
            // Another Ψ: resume the kept prefix that shares the most with it,
            // and keep this one for the switch back.
            let best = self
                .worlds
                .iter()
                .enumerate()
                .map(|(k, (mark, prefix))| (k, psi.bindings.common_shared_prefix(mark).min(prefix.len())))
                .max_by_key(|&(_, c)| c)
                .filter(|&(_, c)| c > common);
            let current = self.mark.take().map(|mark| (mark, std::mem::take(&mut self.prefix)));
            if let Some((k, c)) = best {
                let (mark, prefix) = self.worlds.remove(k);
                self.mark = Some(mark);
                self.prefix = prefix;
                self.digests.clear();
                common = c;
            }
            if let Some((mark, prefix)) = current {
                if best.is_none() {
                    self.prefix = prefix.clone();
                    self.mark = Some(mark.clone());
                }
                self.worlds.push((mark, prefix));
                if self.worlds.len() > KEPT_WORLDS {
                    self.worlds.remove(0);
                }
            }
        }
        // If we still need to hash a chunk of bindings (e.g. a fresh worker
        // or a resident edit after `begin_run`), check the shared cross-run /
        // cross-worker assumption-free world table first.
        let target_len = psi.bindings.len().min(psi.consts());
        if common + 16 <= target_len {
            let shared_hit = {
                let mut guard = shared.lock().unwrap();
                let best_idx = guard
                    .worlds
                    .iter()
                    .enumerate()
                    .filter_map(|(idx, (mark, prefix))| {
                        let c = psi.bindings.common_shared_prefix(mark).min(prefix.len());
                        (c > common).then_some((idx, c))
                    })
                    .max_by_key(|&(_, c)| c);
                best_idx.map(|(idx, c)| {
                    // Promote LRU hit to the back so active shared prefixes
                    // (`SUPPORT`, `WRITE_ELF_IMPORTS`, etc.) are not evicted by
                    // transient leaf worlds.
                    let entry = guard.worlds.remove(idx);
                    let mark = entry.0.clone();
                    let prefix = Arc::clone(&entry.1);
                    guard.worlds.push(entry);
                    (c, mark, prefix)
                })
            };
            if let Some((c, mark, prefix)) = shared_hit {
                self.prefix = prefix[..c].to_vec();
                self.mark = Some(mark);
                self.has_assumptions = false;
                self.pending = None;
                self.statement = None;
                self.digests.clear();
                common = c;
            }
        }
        if common < self.prefix.len() {
            self.prefix.truncate(common);
            self.digests.clear();
        }
        // Extend lazily: bindings past `common` start as `Uncomputed` and are
        // materialized on demand only when a walked declaration actually
        // references them.
        while self.prefix.len() < psi.bindings.len() {
            let i = self.prefix.len();
            let slot = match (self.pending.take(), self.statement.take()) {
                // A variable of Ψ is nothing a key may mention: the walk
                // reads a free reference as a constant (`merkle`'s module
                // docs), and a binding past the signature is poison to
                // whatever does name it.
                _ if i >= psi.consts() => PrefixSlot::Poison,
                (Some((idx, b, h)), _) if idx == i && b == psi.bindings[i] => PrefixSlot::from_option(h),
                (_, Some((idx, b, h))) if idx == i && b == psi.bindings[i] => PrefixSlot::from_option(h),
                _ => PrefixSlot::Uncomputed,
            };
            self.prefix.push(slot);
        }
        self.pending = None;
        self.statement = None;
        self.mark = Some(psi.bindings.mark());
    }

    /// Publish newly materialized slots into `Shared::worlds` so sibling
    /// workers and later forks inherit them without re-hashing.
    fn maybe_publish_shared(&mut self, psi: &GlobalCtx, shared: &Mutex<Shared>) {
        if self.has_assumptions
            || self.newly_materialized < 16
            || psi.consts() != psi.bindings.len()
        {
            return;
        }
        let Some(mark) = self.mark.clone() else {
            return;
        };
        let mut snap = self.prefix.clone();
        let mut guard = shared.lock().unwrap();
        if let Some(pos) = guard.worlds.iter().position(|(m, p)| {
            p.len() <= snap.len() && psi.bindings.common_shared_prefix(m) == p.len()
        }) {
            let (_, prev) = guard.worlds.remove(pos);
            for (dst, &src) in snap.iter_mut().zip(prev.iter()) {
                if *dst == PrefixSlot::Uncomputed && src != PrefixSlot::Uncomputed {
                    *dst = src;
                }
            }
        }
        guard.worlds.push((mark, Arc::new(snap)));
        if guard.worlds.len() > SHARED_WORLDS {
            guard.worlds.remove(0);
        }
        self.newly_materialized = 0;
    }

    /// The statement key of `binding` about to land at `psi.bindings.len()`,
    /// remembering its interface hash for `sync`. `None` when unhashable.
    fn statement_key(
        &mut self,
        psi: &GlobalCtx,
        binding: &heather_kernel::term::GlobalBinding,
        shared: &Mutex<Shared>,
    ) -> Option<(Hash, Hash)> {
        if !is_signature(psi) {
            return None;
        }
        self.sync(psi, shared);
        let at = self.prefix.len();
        let iface = match &self.statement {
            Some((idx, b, h)) if *idx == at && b == binding => *h,
            _ => {
                let (h, mat) = merkle::interface_hash_lazy(psi, &mut self.prefix, at, binding, &mut self.digests);
                self.newly_materialized += mat;
                self.maybe_publish_shared(psi, shared);
                self.statement = Some((at, binding.clone(), h));
                h
            }
        };
        let iface = iface?;
        Some((iface, merkle::statement_key_of(&iface)))
    }

    /// Interface hash and check key for the item at the gate, or `None` if
    /// either is unhashable (§3.1: fail closed, never cache). Also reports
    /// whether a fresh hash computation occurred (`true` on miss).
    fn identify(
        &mut self,
        psi: &GlobalCtx,
        item: &GateItem<'_>,
        shared: &Mutex<Shared>,
    ) -> (bool, Option<(Hash, Hash)>) {
        if !is_signature(psi) {
            return (false, None);
        }
        let at = psi.bindings.len();
        if let Some(q) = self.open.get(&at).and_then(|qs| {
            // This fast path runs before sync. Equal syntax at the same
            // depth can refer to different definitions on another fork.
            if psi.bindings.common_shared_prefix(self.mark.as_ref()?) != at {
                return None;
            }
            qs.iter().find(|q| {
                q.withheld == psi.withheld
                    && q.opaque == item.opaque
                    && q.name == item.name
                    && q.layer == item.layer
                    && q.level == *item.level
                    && q.ctx == *item.ctx
                    && q.ty == *item.ty
                    && q.body == *item.body
            })
        }) {
            return (false, q.answer);
        }
        self.open.split_off(&(at + 1));
        if let Some(qs) = self.open.get_mut(&at) {
            if item.lands_in_psi {
                qs.retain(|q| !q.lands_in_psi);
            }
        }
        self.sync(psi, shared);
        heather_elab::stats::count(heather_elab::stats::Counter::CacheHashes);
        let _phase = heather_elab::stats::guard(heather_elab::stats::Timer::CacheHash);
        let binding = item.binding();
        if std::env::var_os("HEATHER_MERKLE_SHARE").is_some() {
            eprintln!("merkle-item\t{}\t{}\t{}", item.name, self.prefix.len(), item.opaque);
        }
        let (iface, mat1) = merkle::interface_hash_lazy(psi, &mut self.prefix, at, &binding, &mut self.digests);
        self.newly_materialized += mat1;
        if item.lands_in_psi {
            self.pending = Some((self.prefix.len(), binding, iface));
        }
        let mut mat2 = 0;
        let answer = (|| {
            let iface = iface?;
            let (key, m) = merkle::check_key_lazy(psi, &mut self.prefix, at, item.body, item.opaque, &iface, &mut self.digests);
            mat2 = m;
            let key = key?;
            let key = match psi.withheld.as_deref() {
                Some(withheld) => {
                    let mut h = crate::sha256::Sha256::new();
                    h.update(b"heather-withheld-check\0");
                    h.update(&key);
                    for (at, arity) in withheld.entries() {
                        h.update(&(at as u64).to_le_bytes());
                        h.update(&arity.to_le_bytes());
                    }
                    h.finish()
                }
                None => key,
            };
            Some((iface, key))
        })();
        self.newly_materialized += mat2;
        self.maybe_publish_shared(psi, shared);
        self.open.entry(at).or_default().push(OpenQuestion {
            withheld: psi.withheld.clone(),
            name: item.name.to_string(),
            opaque: item.opaque,
            lands_in_psi: item.lands_in_psi,
            layer: item.layer,
            level: item.level.clone(),
            ctx: item.ctx.clone(),
            ty: item.ty.clone(),
            body: item.body.clone(),
            answer,
        });
        (true, answer)
    }

    /// Close a question: it has been answered (an `admits` hit, or the
    /// `accepted` that follows a miss), so nothing will ask it again.
    fn close(&mut self, psi: &GlobalCtx, item: &GateItem<'_>) {
        let at = psi.bindings.len();
        if let Some(qs) = self.open.get_mut(&at) {
            qs.retain(|q| {
                !(q.opaque == item.opaque
                    && q.name == item.name
                    && q.layer == item.layer
                    && q.level == *item.level
                    && q.ctx == *item.ctx
                    && q.ty == *item.ty
                    && q.body == *item.body)
            });
            if qs.is_empty() {
                self.open.remove(&at);
            }
        }
    }
}

/// Separate domain for withheld checks that unfolded zero withheld bodies
/// (`glued.is_empty()`), so `admits` can distinguish zero-glued verdicts from
/// glued ones without changing the on-disk verdict store format.
fn withheld_noglue_key(key: &Hash) -> Hash {
    let mut h = crate::sha256::Sha256::new();
    h.update(b"heather-withheld-check-noglue\0");
    h.update(key);
    h.finish()
}

impl KernelGate for Cache {
    fn admits(&self, psi: &GlobalCtx, item: &GateItem<'_>) -> bool {
        let mut local = self.local.lock().unwrap();
        let (hashed, answer) = local.identify(psi, item, &self.shared);
        let mut shared = self.shared.lock().unwrap();
        if hashed {
            shared.counts.hashed += 1;
        }
        let Some((_, key)) = answer else {
            shared.counts.checked += 1;
            return false;
        };
        if let Some(withheld) = psi.withheld.as_deref() {
            let noglue_key = withheld_noglue_key(&key);
            if shared.store.contains(&noglue_key) {
                shared.counts.hits += 1;
                drop(shared);
                local.close(psi, item);
                return true;
            }
            if shared.store.contains(&key) {
                shared.counts.hits += 1;
                drop(shared);
                local.close(psi, item);
                // The cached verdict glued at least one withheld definition:
                // report the withheld boundary to any active recording so
                // early cutoff never treats this declaration as body-free.
                let positions: Vec<usize> = withheld.entries().map(|(at, _)| at).collect();
                heather_kernel::withheld::observe(&positions);
                return true;
            }
            shared.counts.checked += 1;
            return false;
        }
        if shared.store.contains(&key) {
            shared.counts.hits += 1;
            drop(shared);
            // A hit ends the question: no `accepted` follows.
            local.close(psi, item);
            true
        } else {
            shared.counts.checked += 1;
            false
        }
    }

    fn accepted(&self, psi: &GlobalCtx, item: &GateItem<'_>, unsealed: &[usize], glued: &[usize]) {
        let mut local = self.local.lock().unwrap();
        if unsealed.is_empty() {
            let (hashed, answer) = local.identify(psi, item, &self.shared);
            let stmt_key = if let Some((iface, _)) = answer
                && item.opaque
                && item.lands_in_psi
                && item.ctx.len() == 0
                && psi.withheld.is_none()
            {
                Some((merkle::statement_key_of(&iface), iface))
            } else {
                None
            };
            local.close(psi, item);
            drop(local);
            let mut shared = self.shared.lock().unwrap();
            if hashed {
                shared.counts.hashed += 1;
            }
            if let Some((iface, key)) = answer {
                let store_key = if psi.withheld.is_some() && glued.is_empty() {
                    withheld_noglue_key(&key)
                } else {
                    key
                };
                shared.store.insert(store_key, iface, item.name);
                if let Some((statement, iface)) = stmt_key {
                    shared.store.insert(statement, iface, STATEMENT_ENTRY);
                }
            }
        } else {
            let (hashed, _) = local.identify(psi, item, &self.shared);
            local.close(psi, item);
            drop(local);
            if hashed {
                self.shared.lock().unwrap().counts.hashed += 1;
            }
        }
    }

    fn abandon(&self, psi: &GlobalCtx) {
        let mut local = self.local.lock().unwrap();
        let at = psi.bindings.len();
        local.open.split_off(&at);
        if local.pending.as_ref().is_some_and(|(index, _, _)| *index >= at) {
            local.pending = None;
        }
    }

    fn admits_replay(&self, key: &[u8; 32]) -> bool {
        let mut shared = self.shared.lock().unwrap();
        let hit = shared.store.contains(key);
        if hit {
            shared.counts.replay_hits += 1;
        }
        hit
    }

    fn replay_accepted(&self, key: &[u8; 32]) {
        self.shared.lock().unwrap().store.insert(*key, *key, REPLAY_ENTRY);
    }

    fn admits_statement(&self, psi: &GlobalCtx, binding: &heather_kernel::term::GlobalBinding) -> bool {
        let key = self.local.lock().unwrap().statement_key(psi, binding, &self.shared).map(|(_, k)| k);
        let mut shared = self.shared.lock().unwrap();
        let hit = key.is_some_and(|k| shared.store.contains(&k));
        if hit {
            shared.counts.statement_hits += 1;
        } else {
            shared.counts.statements_checked += 1;
        }
        hit
    }

    fn statement_accepted(&self, psi: &GlobalCtx, binding: &heather_kernel::term::GlobalBinding, unsealed: &[usize]) {
        if !unsealed.is_empty() {
            return;
        }
        let pair = self.local.lock().unwrap().statement_key(psi, binding, &self.shared);
        if let Some((iface, key)) = pair {
            self.shared.lock().unwrap().store.insert(key, iface, STATEMENT_ENTRY);
        }
    }

    fn assumption(
        &self,
        psi: &GlobalCtx,
        _name: &str,
        binding: &heather_kernel::term::GlobalBinding,
    ) {
        {
            let mut local = self.local.lock().unwrap();
            let local = &mut *local;
            local.sync(psi, &self.shared);
            local.has_assumptions = true;
            let at = local.prefix.len();
            let (hash, _) = merkle::assumption_interface_hash_lazy(psi, &mut local.prefix, at, binding, &mut local.digests);
            local.pending = Some((at, binding.clone(), hash));
        }
        self.shared.lock().unwrap().counts.checked += 1;
    }

    fn fork_for_worker(&self) -> Option<Arc<dyn KernelGate>> {
        let snap = self.local.lock().unwrap();
        let forked = PrefixState {
            prefix: snap.prefix.clone(),
            has_assumptions: snap.has_assumptions,
            pending: None,
            statement: None,
            mark: snap.mark.clone(),
            open: BTreeMap::new(),
            worlds: snap.worlds.clone(),
            digests: merkle::DigestMemo::default(),
            newly_materialized: 0,
        };
        drop(snap);
        Some(Arc::new(Cache {
            shared: Arc::clone(&self.shared),
            local: Mutex::new(forked),
        }))
    }
}
