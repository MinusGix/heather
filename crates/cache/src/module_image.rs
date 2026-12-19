//! Content-addressed persistent storage for checked semantic module images.
//!
//! This layer owns filesystem and rebuild policy; `heather-elab` owns only
//! the semantic bytes and their bounded inert decoder. A cache hit is still
//! replayed through the kernel before publication.

use std::fmt;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use heather_elab::{
    Lint, LintFix, LintProfile, ModuleDelta, ModuleDependencyIdentity, ModuleImageDecodeError,
    ModuleImageLimits, Span, Warning,
};
use heather_kernel::term::GlobalCtx;

use crate::sha256::{Sha256, hex, sha256};
use crate::{ELABORATOR_SEMANTICS, KERNEL_SEMANTICS};

const MAGIC: &[u8; 8] = b"HTHCACH\x07";
const DOMAIN_KEY: &[u8] = b"heather/module-cache-key/4\0";
const DOMAIN_INTERFACE: &[u8] = b"heather/module-interface/1\0";
const DOMAIN_SEMANTICS: &[u8] = b"heather/module-semantics/1\0";
const DOMAIN_RELOCATED: &[u8] = b"heather/module-relocated/1\0";
const DOMAIN_SOURCE: &[u8] = b"heather/module-source/1\0";
/// magic, cache key, producing semantics, interface hash, semantic length,
/// warning count, world-record length, expected refusals, binding count,
/// opened-dependencies count, semantic content hash. The first 104 bytes are
/// what `scripts/sentinel` reads; they keep their places across format versions.
const HEADER: usize = 8 + 32 + 32 + 32 + 8 + 8 + 8 + 8 + 8 + 8 + 32;
const CHECKSUM: usize = 32;
static TEMP_ID: AtomicU64 = AtomicU64::new(0);

/// Which elaborator and kernel produced an image.
///
/// This is deliberately **not** part of [`ModuleCacheKey`]: the key names
/// *what* was elaborated (source, dependencies, options), the semantics
/// identity names *who* elaborated it. Keeping them apart lets a reader choose
/// [`ImageFreshness::AcceptStale`] and replay an image its own build did not
/// write — sound, because replay rechecks every kernel binding with the
/// reader's kernel — instead of paying a cold rebuild after every edit to the
/// compiler's Rust sources.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SemanticsIdentity([u8; 32]);

impl SemanticsIdentity {
    /// The identity of this build: the elaborator fingerprint (which already
    /// covers the kernel's sources) and the kernel fingerprint, hashed
    /// together.
    pub fn current() -> Self {
        Self::of(ELABORATOR_SEMANTICS, KERNEL_SEMANTICS)
    }

    /// An identity for arbitrary fingerprints. Tests and tools use it to
    /// stand in for another build; ordinary code wants [`Self::current`].
    pub fn of(elaborator: &str, kernel: &str) -> Self {
        let mut h = Sha256::new();
        h.update(DOMAIN_SEMANTICS);
        put_bytes(&mut h, elaborator.as_bytes());
        put_bytes(&mut h, kernel.as_bytes());
        Self(h.finish())
    }

    pub fn bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    /// The identity an image carries when it was not elaborated but
    /// **relocated** by this build from an image of the same source over
    /// another dependency world (`docs/infrastructure/module-interface-cutoff-design.md`).
    /// It is not [`Self::current`], so [`ImageFreshness::Exact`] never
    /// replays one: the exact lane keeps elaborating every module it
    /// misses, and stays the reference the relocation is compared against.
    pub fn relocated() -> Self {
        let mut h = Sha256::new();
        h.update(DOMAIN_RELOCATED);
        h.update(&Self::current().0);
        Self(h.finish())
    }

    /// A short rendering for notices.
    pub fn short(self) -> String {
        hex(&self.0).chars().take(12).collect()
    }
}

/// How a reader treats an image produced by a different build.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum ImageFreshness {
    /// Only images this exact elaborator and kernel wrote are replayed; any
    /// other is an ordinary miss and is rebuilt (and overwritten). The final
    /// gate: a warm run proves the *current* frontend still produces this
    /// world.
    #[default]
    Exact,
    /// Images from any build whose format this reader decodes are replayed,
    /// kernel-rechecked as always, and reported as stale. Sound by
    /// construction; what it does not verify is that the current frontend
    /// would elaborate the unchanged module identically. An inner-loop
    /// policy, never a final verification's.
    AcceptStale,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ModuleCacheKey([u8; 32]);

impl ModuleCacheKey {
    /// The content identity of an elaboration: module name, exact source,
    /// checking options and the ordered dependency interfaces. The producing
    /// build is recorded in the artifact instead ([`SemanticsIdentity`]), so
    /// a source that has not changed keeps one key across compiler edits.
    ///
    /// The image and interface encodings' versions are part of it: after a
    /// format bump no stored image answers for a key. Before, the planner
    /// (`recorded_interface`, which reads the header alone) counted an image
    /// of the old format as built while every load rejected it, so under
    /// [`ImageFreshness::AcceptStale`] the gate's build step left the whole
    /// closure above the first such module to one folder process, which met
    /// the CPU rail (`issues/library-gate-native-tests-fresh-box-rail.md`).
    pub fn for_source(
        module: &str,
        source: &str,
        dependencies: &ModuleDependencyIdentity,
        lint_profile: LintProfile,
    ) -> Self {
        Self::for_source_hash(module, &sha256(source.as_bytes()), dependencies, lint_profile)
    }

    /// [`Self::for_source`] when the caller already holds the SHA-256 of the
    /// source bytes (e.g. a resident server whose file cache verified the bytes).
    pub fn for_source_hash(
        module: &str,
        source_hash: &[u8; 32],
        dependencies: &ModuleDependencyIdentity,
        lint_profile: LintProfile,
    ) -> Self {
        let mut h = Sha256::new();
        h.update(DOMAIN_KEY);
        h.update(&heather_elab::image_format());
        put_bytes(&mut h, module.as_bytes());
        h.update(source_hash);
        h.update(&[match lint_profile {
            LintProfile::Default => 0,
            LintProfile::Stdlib => 1,
        }]);
        h.update(&(dependencies.ordered_interface_hashes().len() as u64).to_le_bytes());
        for dependency in dependencies.ordered_interface_hashes() {
            h.update(dependency);
        }
        Self(h.finish())
    }

    pub fn bytes(self) -> [u8; 32] {
        self.0
    }

    pub fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }
}

/// The identity of a module's source alone — name, text, lint profile — with
/// no dependency world: what finds a relocation candidate, an image of the
/// same text over another world (`docs/infrastructure/module-interface-cutoff-design.md`
/// §2). Never a cache key: what the candidate is accepted on is its world
/// record, checked against the world it is moved onto.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SourceKey([u8; 32]);

impl SourceKey {
    pub fn for_source(module: &str, source: &str, lint_profile: LintProfile) -> Self {
        let mut h = Sha256::new();
        h.update(DOMAIN_SOURCE);
        // A candidate of another format could not be decoded to be moved.
        h.update(&heather_elab::image_format());
        put_bytes(&mut h, module.as_bytes());
        h.update(&sha256(source.as_bytes()));
        h.update(&[match lint_profile {
            LintProfile::Default => 0,
            LintProfile::Stdlib => 1,
        }]);
        Self(h.finish())
    }

    /// [`Self::for_source`] for a module with tactic-only imports (`import … for tactics;`):
    /// includes the ordered interface hashes of the tactic-only dependency
    /// closure (`wide \ canon`) so a stale-relocation candidate is only ever
    /// considered when the tactic world itself is unchanged.
    pub fn for_source_with_tactics(
        module: &str,
        source: &str,
        lint_profile: LintProfile,
        tactic_identities: &[[u8; 32]],
    ) -> Self {
        if tactic_identities.is_empty() {
            return Self::for_source(module, source, lint_profile);
        }
        let mut h = Sha256::new();
        h.update(DOMAIN_SOURCE);
        h.update(&heather_elab::image_format());
        put_bytes(&mut h, module.as_bytes());
        h.update(&sha256(source.as_bytes()));
        h.update(&[match lint_profile {
            LintProfile::Default => 0,
            LintProfile::Stdlib => 1,
        }]);
        h.update(b"heather/tactic-source/1\0");
        h.update(&(tactic_identities.len() as u64).to_le_bytes());
        for id in tactic_identities {
            h.update(id);
        }
        Self(h.finish())
    }
}

/// What an image records about the dependency world it was elaborated over,
/// so it can be moved onto another world that differs only in what the
/// module never observed (`docs/infrastructure/module-interface-cutoff-design.md` §2).
/// Advisory: a wrong record can make a relocation fail its replay or be
/// refused, and the relocated delta is kernel-rechecked like any image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorldRecord {
    /// The dependency prefix's length: the base the image's positions count
    /// from.
    pub base: u64,
    /// The world's modules, in load order.
    pub modules: Vec<String>,
    /// Every dependency binding the image refers to, by content.
    pub references: Vec<WorldReference>,
    /// Digest of the world's registries: every module with registry events,
    /// its projection with positions replaced by content.
    pub registry: [u8; 32],
    /// Names the elaboration looked up that its source does not spell (an
    /// operator's fallback name, a tactic's lemma), by last `::` segment.
    pub lookups: Vec<String>,
    /// Digest of what the module's identifiers and [`Self::lookups`] resolve
    /// to in the world.
    pub names: [u8; 32],
}

/// One dependency binding an image refers to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WorldReference {
    /// Its position in the old world.
    pub abs: u64,
    /// Its module, an index into [`WorldRecord::modules`].
    pub module: u32,
    /// Its content identity (`merkle::interface_hash`).
    pub hash: [u8; 32],
    /// Which of the module's bindings with this identity it is, counting
    /// from the first; and how many there were.
    pub rank: u32,
    pub count: u32,
}

impl WorldRecord {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.base.to_le_bytes());
        out.extend_from_slice(&(self.modules.len() as u64).to_le_bytes());
        for module in &self.modules {
            out.extend_from_slice(&(module.len() as u64).to_le_bytes());
            out.extend_from_slice(module.as_bytes());
        }
        out.extend_from_slice(&(self.references.len() as u64).to_le_bytes());
        for r in &self.references {
            out.extend_from_slice(&r.abs.to_le_bytes());
            out.extend_from_slice(&r.module.to_le_bytes());
            out.extend_from_slice(&r.hash);
            out.extend_from_slice(&r.rank.to_le_bytes());
            out.extend_from_slice(&r.count.to_le_bytes());
        }
        out.extend_from_slice(&(self.lookups.len() as u64).to_le_bytes());
        for name in &self.lookups {
            out.extend_from_slice(&(name.len() as u64).to_le_bytes());
            out.extend_from_slice(name.as_bytes());
        }
        out.extend_from_slice(&self.registry);
        out.extend_from_slice(&self.names);
    }

    fn decode(bytes: &[u8], limits: ModuleImageLimits) -> Result<Self, ModuleCacheError> {
        let corrupt = ModuleCacheError::Corrupt("module world record is malformed");
        // A count past `usize` (a 32-bit target, `crates/web`) reads as
        // `usize::MAX`, which every limit below refuses.
        let mut at = 0;
        let mut take = |n: usize| -> Result<&[u8], ModuleCacheError> {
            let end = at + n;
            if end > bytes.len() {
                return Err(ModuleCacheError::Corrupt("module world record is malformed"));
            }
            let out = &bytes[at..end];
            at = end;
            Ok(out)
        };
        let base = u64::from_le_bytes(take(8)?.try_into().unwrap());
        let count = usize::try_from(u64::from_le_bytes(take(8)?.try_into().unwrap())).unwrap_or(usize::MAX);
        if count > limits.max_sequence {
            return Err(corrupt);
        }
        let mut modules = Vec::with_capacity(count);
        for _ in 0..count {
            let len = usize::try_from(u64::from_le_bytes(take(8)?.try_into().unwrap())).unwrap_or(usize::MAX);
            if len > limits.max_string_bytes {
                return Err(ModuleCacheError::Corrupt("module world record is malformed"));
            }
            let name = std::str::from_utf8(take(len)?)
                .map_err(|_| ModuleCacheError::Corrupt("module world record is malformed"))?;
            modules.push(name.to_string());
        }
        let count = usize::try_from(u64::from_le_bytes(take(8)?.try_into().unwrap())).unwrap_or(usize::MAX);
        if count > limits.max_sequence {
            return Err(ModuleCacheError::Corrupt("module world record is malformed"));
        }
        let mut references = Vec::with_capacity(count);
        for _ in 0..count {
            let abs = u64::from_le_bytes(take(8)?.try_into().unwrap());
            let module = u32::from_le_bytes(take(4)?.try_into().unwrap());
            let hash: [u8; 32] = take(32)?.try_into().unwrap();
            let rank = u32::from_le_bytes(take(4)?.try_into().unwrap());
            let count = u32::from_le_bytes(take(4)?.try_into().unwrap());
            if module as usize >= modules.len() || rank >= count || abs >= base {
                return Err(ModuleCacheError::Corrupt("module world record is malformed"));
            }
            references.push(WorldReference { abs, module, hash, rank, count });
        }
        let count = usize::try_from(u64::from_le_bytes(take(8)?.try_into().unwrap())).unwrap_or(usize::MAX);
        if count > limits.max_sequence {
            return Err(ModuleCacheError::Corrupt("module world record is malformed"));
        }
        let mut lookups = Vec::with_capacity(count);
        for _ in 0..count {
            let len = usize::try_from(u64::from_le_bytes(take(8)?.try_into().unwrap())).unwrap_or(usize::MAX);
            if len > limits.max_string_bytes {
                return Err(ModuleCacheError::Corrupt("module world record is malformed"));
            }
            let name = std::str::from_utf8(take(len)?)
                .map_err(|_| ModuleCacheError::Corrupt("module world record is malformed"))?;
            lookups.push(name.to_string());
        }
        let registry: [u8; 32] = take(32)?.try_into().unwrap();
        let names: [u8; 32] = take(32)?.try_into().unwrap();
        if at != bytes.len() {
            return Err(ModuleCacheError::Corrupt("module world record has trailing bytes"));
        }
        Ok(Self { base, modules, references, lookups, registry, names })
    }
}

fn put_bytes(h: &mut Sha256, bytes: &[u8]) {
    h.update(&(bytes.len() as u64).to_le_bytes());
    h.update(bytes);
}

pub struct LoadedModule {
    pub delta: ModuleDelta,
    pub warnings: Vec<Warning>,
    /// The build that wrote the image when it is not this one. `None` for
    /// an image of the current build; only [`ImageFreshness::AcceptStale`]
    /// ever loads a `Some`.
    pub stale: Option<SemanticsIdentity>,
    /// V1 conservatively identifies the complete semantic artifact. A later
    /// interface projection can stop proof-only edits invalidating consumers
    /// without changing the loader/storage boundary.
    pub interface_hash: [u8; 32],
    /// What the image recorded about its dependency world, when its writer
    /// could say (`docs/infrastructure/module-interface-cutoff-design.md` §2).
    pub world: Option<WorldRecord>,
    /// Declarations the module's `expect-error` directives say are refused,
    /// and its writer saw refused that way; zero for a module that checked
    /// whole. The delta holds the module's other items
    /// (`docs/infrastructure/module-dag-design.md` §11).
    pub refusals: usize,
    /// The SHA-256 of the semantic bytes `delta` was decoded from: with the
    /// world it is replayed over, what a whole-replay verdict is keyed by
    /// (`docs/infrastructure/module-dag-design.md` §13).
    pub content: [u8; 32],
}

/// Header-verified metadata of an exact-build cached module image whose
/// semantic payload was NOT decoded yet — enough to check a whole-replay
/// voucher in O(1) and skip `world_before`, AST decode, relocation, and
/// merkle walk when no later module needs this module's elaborated state.
pub struct VouchedModule {
    pub binding_count: usize,
    pub opened_deps_count: usize,
    pub interface_hash: [u8; 32],
    pub content: [u8; 32],
    pub warnings: Vec<Warning>,
    pub refusals: usize,
}

/// 192-byte header peek of an exact-build cached module image, without reading
/// or hashing the semantic payload. Used to defer tactic-only dependencies on
/// warm cache hits and materialize them only if a cache miss needs their world.
pub struct ImageHeader {
    pub interface_hash: [u8; 32],
    pub binding_count: usize,
    pub opened_deps_count: usize,
    pub refusals: usize,
    pub content: [u8; 32],
}

#[derive(Debug)]
pub enum ModuleCacheError {
    Io(std::io::Error),
    Corrupt(&'static str),
    Decode(ModuleImageDecodeError),
    /// The image would be refused by its own reader, so it was not written:
    /// a stored over-budget image is decoded up to the budget, rejected and
    /// re-published on every warm run
    /// (`issues/semantic-image-over-budget-republished-every-run.md`).
    OverBudget { nodes: u64, limit: u64 },
}

impl fmt::Display for ModuleCacheError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Io(e) => write!(f, "{e}"),
            Self::Corrupt(why) => write!(f, "{why}"),
            Self::Decode(e) => write!(f, "semantic image was rejected: {e}"),
            Self::OverBudget { nodes, limit } => write!(
                f,
                "semantic image has {nodes} syntax nodes, past the decode budget of {limit}; not stored, so a warm run re-elaborates this module"
            ),
        }
    }
}

impl std::error::Error for ModuleCacheError {}

/// A publish the store declined on size, recorded beside the `.latest`
/// pointer so a later `--only` can say so with the number
/// (`issues/check-only-no-stored-image.md`).
///
/// Advisory only — see [`ModuleImageCache::refusal_path`]. The wire form is
/// one line of ASCII so an unknown future variant reads back as `None`
/// rather than as a wrong number.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ImageRefusal {
    /// Past the reader's node budget: the `--only` case this exists for.
    Nodes { nodes: u64, limit: u64 },
    /// Past the byte limit. The same user-visible situation, a different
    /// rail, and a message that must not quote a node count it does not have.
    Bytes { bytes: u64, limit: u64 },
}

impl ImageRefusal {
    fn encode(self) -> String {
        match self {
            Self::Nodes { nodes, limit } => format!("v1 nodes {nodes} {limit}\n"),
            Self::Bytes { bytes, limit } => format!("v1 bytes {bytes} {limit}\n"),
        }
    }

    fn parse(line: &str) -> Option<Self> {
        let mut fields = line.split_whitespace();
        if fields.next()? != "v1" {
            return None;
        }
        let kind = fields.next()?;
        let measured: u64 = fields.next()?.parse().ok()?;
        let limit: u64 = fields.next()?.parse().ok()?;
        match kind {
            "nodes" => Some(Self::Nodes { nodes: measured, limit }),
            "bytes" => Some(Self::Bytes { bytes: measured, limit }),
            _ => None,
        }
    }
}

impl fmt::Display for ImageRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Nodes { nodes, limit } => {
                write!(f, "its image has {nodes} syntax nodes, past the decode budget of {limit}")
            }
            Self::Bytes { bytes, limit } => {
                write!(f, "its image is {bytes} bytes, past the store's limit of {limit}")
            }
        }
    }
}

impl From<std::io::Error> for ModuleCacheError {
    fn from(value: std::io::Error) -> Self {
        Self::Io(value)
    }
}

/// How many bytes of published images the store keeps, beyond the ones a
/// `.latest` pointer names — which are never evicted, since they are what an
/// edited module replays its unchanged declarations from.
///
/// Measured on this repo's own store on 2026-09-19, before there was any
/// retention at all: 3,625 images, 9.2 GiB, of which **116 (0.33 GiB) were
/// named by a pointer and 3,509 (8.85 GiB) were named by nothing**. The
/// unreferenced ones are not garbage — an image is addressed by a content key,
/// so checking out an older tree finds its image again — but the store was
/// growing without bound on a filesystem that has filled before
/// (issues/showcase-harness.md). The budget is what that history costs.
pub const DEFAULT_RETAIN_BYTES: u64 = 4 << 30;
/// Minimum wall-clock interval between directory-wide retention sweeps on a
/// default-budget store. Avoids scanning tens of thousands of `.hmi`/`.latest`
/// files on every single module publish while keeping disk growth bounded.
const DEFAULT_SWEEP_INTERVAL: std::time::Duration = std::time::Duration::from_secs(120);
const SWEEP_STAMP: &str = ".sweep-stamp";

#[derive(Clone)]
pub struct ModuleImageCache {
    dir: PathBuf,
    /// Optional read-only shipped toolchain cache (`<prefix>/share/heather/cache/modules-v1`).
    /// Consulted on reads when absent in `dir`; never written or retimed.
    fallback_dir: Option<PathBuf>,
    limits: ModuleImageLimits,
    retain_bytes: u64,
    sweep_interval: std::time::Duration,
}

impl ModuleImageCache {
    pub fn new(cache_dir: PathBuf) -> Self {
        let dir = cache_dir.join("modules-v1");
        let fallback_dir = crate::readonly_dir()
            .map(|p| p.join("modules-v1"))
            .filter(|fb| fb != &dir);
        Self {
            dir,
            fallback_dir,
            limits: ModuleImageLimits::default(),
            retain_bytes: DEFAULT_RETAIN_BYTES,
            sweep_interval: DEFAULT_SWEEP_INTERVAL,
        }
    }

    pub fn with_limits(cache_dir: PathBuf, limits: ModuleImageLimits) -> Self {
        let dir = cache_dir.join("modules-v1");
        let fallback_dir = crate::readonly_dir()
            .map(|p| p.join("modules-v1"))
            .filter(|fb| fb != &dir);
        Self {
            dir,
            fallback_dir,
            limits,
            retain_bytes: DEFAULT_RETAIN_BYTES,
            sweep_interval: DEFAULT_SWEEP_INTERVAL,
        }
    }

    /// Explicitly attach (or clear) a read-only fallback cache root (the
    /// parent containing `modules-v1/`).
    pub fn with_fallback(mut self, readonly_cache_dir: Option<PathBuf>) -> Self {
        self.fallback_dir = readonly_cache_dir
            .map(|p| p.join("modules-v1"))
            .filter(|fb| fb != &self.dir);
        self
    }

    /// Return `(path, is_fallback)` checking writable `self.dir` first, then
    /// read-only `self.fallback_dir`.
    fn read_path(&self, file_name: &str) -> (PathBuf, bool) {
        let primary = self.dir.join(file_name);
        if primary.exists() {
            crate::record_primary_hit();
            return (primary, false);
        }
        if let Some(fb) = &self.fallback_dir {
            let secondary = fb.join(file_name);
            if secondary.exists() {
                crate::record_readonly_hit();
                return (secondary, true);
            }
        }
        (primary, false)
    }

    fn read_hmi_path(&self, key: ModuleCacheKey) -> (PathBuf, bool) {
        self.read_path(&format!("{}.hmi", hex(&key.0)))
    }

    fn read_latest_path(&self, module: &str, dependencies: &ModuleDependencyIdentity) -> PathBuf {
        self.read_path(&format!("{}.latest", self.world_key(module, dependencies))).0
    }

    fn read_source_path(&self, source: SourceKey) -> PathBuf {
        self.read_path(&format!("{}.src", hex(&source.0))).0
    }

    /// The retention budget, for a caller that wants a smaller store (or a
    /// test that wants to see eviction happen without writing 4 GiB).
    /// Disables the sweep throttle so eviction runs on every publish.
    pub fn with_retention(mut self, retain_bytes: u64) -> Self {
        self.retain_bytes = retain_bytes;
        self.sweep_interval = std::time::Duration::ZERO;
        self
    }

    /// Evict published images, least recently used first, until the store
    /// fits its budget. An image's time is its file's modification time,
    /// which [`Self::load`] sets to the time it was read, so an image every
    /// run replays and none rewrites (a module low in the library, like
    /// `char`) is among the newest rather than the oldest.
    ///
    /// Never evicts an image a `.latest` pointer names: those are the replay
    /// set, and losing one costs a full re-elaboration rather than a slice.
    /// Everything else is a content-addressed hit for some older tree, which
    /// is worth keeping until it is worth more than the disk.
    ///
    /// Best-effort by construction. A concurrent run may publish between the
    /// listing and the unlink, and an image this sweep removes may be one
    /// another process was about to load, or had read and planned to read
    /// again: both outcomes are an ordinary cache miss, which every reader
    /// handles by rebuilding (a semantic session that planned on an image
    /// elaborates the module again, `SemanticSession::rebuild` in the CLI).
    /// Nothing here can produce a wrong answer, only a slower run; and since
    /// reading an image renews it, a run's own images go only once the store
    /// has taken in a whole budget's worth of newer ones while it ran.
    fn sweep(&self) {
        if !self.sweep_interval.is_zero() {
            let stamp = self.dir.join(SWEEP_STAMP);
            let now = std::time::SystemTime::now();
            if let Ok(meta) = std::fs::metadata(&stamp)
                && let Ok(mtime) = meta.modified()
                && now.duration_since(mtime).is_ok_and(|age| age < self.sweep_interval)
            {
                return;
            }
            // Touch the stamp before scanning so concurrent module publishers
            // do not stampede into parallel full-directory sweeps.
            let _ = std::fs::write(&stamp, b"");
        }
        let Ok(entries) = std::fs::read_dir(&self.dir) else { return };
        let mut latest_paths: Vec<PathBuf> = Vec::new();
        let mut images: Vec<(std::time::SystemTime, u64, PathBuf, String)> = Vec::new();
        let mut total: u64 = 0;
        for entry in entries.flatten() {
            let path = entry.path();
            match path.extension().and_then(|e| e.to_str()) {
                Some("latest") => latest_paths.push(path),
                Some("hmi") => {
                    if let Some(stem) = path.file_stem().and_then(|s| s.to_str()).map(str::to_string)
                        && let Ok(meta) = entry.metadata()
                    {
                        let len = meta.len();
                        total = total.saturating_add(len);
                        let when = meta.modified().unwrap_or(std::time::SystemTime::UNIX_EPOCH);
                        images.push((when, len, path, stem));
                    }
                }
                _ => {}
            }
        }
        if total <= self.retain_bytes {
            return;
        }
        // Only read `.latest` pointers when eviction is actually needed.
        let mut pinned: std::collections::HashSet<String> = std::collections::HashSet::with_capacity(latest_paths.len());
        for path in latest_paths {
            if let Ok(bytes) = std::fs::read(&path) {
                if let Ok(key) = <[u8; 32]>::try_from(bytes.as_slice()) {
                    pinned.insert(hex(&key));
                }
            }
        }
        // Oldest first; a pinned image is skipped rather than counted out, so
        // a store whose pointers alone exceed the budget shrinks to them and
        // stops, instead of evicting the replay set it exists to serve.
        images.sort_by_key(|(when, _, _, _)| *when);
        for (_, len, path, stem) in images {
            if total <= self.retain_bytes {
                break;
            }
            if pinned.contains(&stem) {
                continue;
            }
            if std::fs::remove_file(&path).is_ok() {
                total = total.saturating_sub(len);
            }
        }
    }

    pub fn path(&self, key: ModuleCacheKey) -> PathBuf {
        self.dir.join(format!("{}.hmi", hex(&key.0)))
    }

    /// The pointer to the newest image published for `module` over
    /// `dependencies`, whatever its source: what an edited module replays
    /// its unchanged declarations from
    /// (`docs/infrastructure/declaration-slice-replay-design.md` §4). One small file per
    /// (module, dependency world), holding the image's cache key.
    fn latest_path(&self, module: &str, dependencies: &ModuleDependencyIdentity) -> PathBuf {
        self.dir.join(format!("{}.latest", self.world_key(module, dependencies)))
    }

    /// The refusal marker beside [`Self::latest_path`], same (module,
    /// dependency world) key: what the store writes *instead of* a pointer
    /// when it declines an image as over budget
    /// (`issues/check-only-no-stored-image.md`).
    ///
    /// **It is not part of the image or verdict contract.** Nothing decodes
    /// it, nothing keys a hit on it, `load`/`load_previous`/`sweep` do not
    /// consult it, and a lost or corrupt marker costs exactly one less
    /// helpful diagnostic. It exists so `--only` can quote the size at the
    /// run that fails instead of asking the reader to remember an earlier
    /// run's notice.
    fn refusal_path(&self, module: &str, dependencies: &ModuleDependencyIdentity) -> PathBuf {
        self.dir.join(format!("{}.refused", self.world_key(module, dependencies)))
    }

    /// The pointer to the newest image published for a module's exact source
    /// over any dependency world: a relocation candidate
    /// (`docs/infrastructure/module-interface-cutoff-design.md` §2). Like `.latest`, one
    /// small file holding a cache key; unlike it, never a pin.
    fn source_path(&self, source: SourceKey) -> PathBuf {
        self.dir.join(format!("{}.src", hex(&source.0)))
    }

    /// The newest image of this exact source over whatever world it was
    /// elaborated over, decoded against a stand-in prefix of the right
    /// length (relocation replaces it), under the same freshness policy as
    /// [`Self::load`]. `None` when there is none, or it carries no world
    /// record. The stand-in means the delta is only good for
    /// `ModuleDelta::relocate`: replaying it as it is would fail the
    /// dependency checks, as it should.
    pub fn load_candidate(
        &self,
        source: SourceKey,
        source_len: usize,
        freshness: ImageFreshness,
    ) -> Result<Option<LoadedModule>, ModuleCacheError> {
        let pointer = match std::fs::read(self.read_source_path(source)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        let Ok(key) = <[u8; 32]>::try_from(pointer.as_slice()) else {
            return Err(ModuleCacheError::Corrupt("module source pointer has the wrong length"));
        };
        let Some(base) = self.peek_world_base(ModuleCacheKey(key))? else {
            return Ok(None);
        };
        let base = usize::try_from(base)
            .ok()
            .filter(|base| *base <= self.limits.max_sequence.saturating_mul(64))
            .ok_or(ModuleCacheError::Corrupt("module world record base is implausible"))?;
        let stand_in = GlobalCtx::new(vec![heather_kernel::term::GlobalBinding::Ctx; base]);
        self.load(ModuleCacheKey(key), stand_in, source_len, freshness)
    }

    /// The image the store's source pointer names for `source`
    /// ([`Self::load_candidate`]'s pointer): the newest image of that exact
    /// source over whatever world it was elaborated over, if the store still
    /// holds it. What `heather web-bundle` ships.
    pub fn image_for_source(&self, source: SourceKey) -> Result<Option<PathBuf>, ModuleCacheError> {
        let pointer = match std::fs::read(self.read_source_path(source)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        let Ok(key) = <[u8; 32]>::try_from(pointer.as_slice()) else {
            return Err(ModuleCacheError::Corrupt("module source pointer has the wrong length"));
        };
        let (path, _) = self.read_hmi_path(ModuleCacheKey(key));
        Ok(path.exists().then_some(path))
    }

    /// The cache key an artifact's header carries, for [`Self::decode`] of
    /// bytes whose key the caller does not compute (`crates/web`: an image
    /// fetched by module name, held to its source and dependencies by the
    /// replay's own checks instead). `None` when the header is not one.
    pub fn key_of(bytes: &[u8]) -> Option<ModuleCacheKey> {
        if bytes.len() < HEADER + CHECKSUM || &bytes[..8] != MAGIC {
            return None;
        }
        Some(ModuleCacheKey(bytes[8..40].try_into().ok()?))
    }

    /// The world record's base from an artifact's bytes: the length of the
    /// stand-in prefix to [`Self::decode`] it over before it is moved.
    /// `None` when it carries no world record.
    pub fn world_base_of(bytes: &[u8]) -> Option<u64> {
        Self::key_of(bytes)?;
        let semantic_len = usize::try_from(u64::from_le_bytes(bytes[104..112].try_into().ok()?)).ok()?;
        let world_len = u64::from_le_bytes(bytes[120..128].try_into().ok()?);
        if world_len < 9 {
            return None;
        }
        let at = HEADER.checked_add(semantic_len)?;
        let record = bytes.get(at..at.checked_add(9)?)?;
        (record[0] == 1).then(|| u64::from_le_bytes(record[1..9].try_into().unwrap()))
    }

    /// The world record's base, read without decoding the image: what the
    /// stand-in prefix of [`Self::load_candidate`] must be as long as.
    fn peek_world_base(&self, key: ModuleCacheKey) -> Result<Option<u64>, ModuleCacheError> {
        let mut head = [0u8; HEADER + 9];
        let mut file = match std::fs::File::open(self.read_hmi_path(key).0) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        use std::io::{Seek, SeekFrom};
        if file.read_exact(&mut head[..HEADER]).is_err() || &head[..8] != MAGIC {
            return Ok(None);
        }
        let semantic_len = u64::from_le_bytes(head[104..112].try_into().unwrap());
        let world_len = u64::from_le_bytes(head[120..128].try_into().unwrap());
        if world_len < 9 {
            return Ok(None);
        }
        file.seek(SeekFrom::Start(HEADER as u64 + semantic_len))?;
        let mut flag_and_base = [0u8; 9];
        if file.read_exact(&mut flag_and_base).is_err() || flag_and_base[0] != 1 {
            return Ok(None);
        }
        Ok(Some(u64::from_le_bytes(flag_and_base[1..9].try_into().unwrap())))
    }

    fn world_key(&self, module: &str, dependencies: &ModuleDependencyIdentity) -> String {
        let mut h = Sha256::new();
        h.update(b"heather-module-latest-v1\0");
        put_bytes(&mut h, module.as_bytes());
        h.update(&(dependencies.ordered_interface_hashes().len() as u64).to_le_bytes());
        for dependency in dependencies.ordered_interface_hashes() {
            h.update(dependency);
        }
        hex(&h.finish())
    }

    /// Why the store last declined to publish this module over this
    /// dependency world, if it did and no publish has succeeded since.
    /// Best-effort and advisory: `None` means "no marker", never "the image
    /// fits".
    pub fn refusal(
        &self,
        module: &str,
        dependencies: &ModuleDependencyIdentity,
    ) -> Option<ImageRefusal> {
        let text = std::fs::read_to_string(self.refusal_path(module, dependencies)).ok()?;
        ImageRefusal::parse(text.trim())
    }

    /// Record (or clear) the marker. Every failure is swallowed: a store that
    /// cannot write a diagnostic file still published, or still refused, and
    /// the caller's own result is the answer.
    fn note_refusal(
        &self,
        module: &str,
        dependencies: &ModuleDependencyIdentity,
        refusal: Option<ImageRefusal>,
    ) {
        let path = self.refusal_path(module, dependencies);
        match refusal {
            Some(refusal) => {
                // The refusal is reached before `publish_as` creates the
                // store directory, so the marker is the first thing a store
                // that has never published anything writes.
                let _ = std::fs::create_dir_all(&self.dir);
                let temp = temporary_sibling(&path);
                if std::fs::write(&temp, refusal.encode())
                    .and_then(|()| std::fs::rename(&temp, &path))
                    .is_err()
                {
                    let _ = std::fs::remove_file(&temp);
                }
            }
            None => {
                let _ = std::fs::remove_file(&path);
            }
        }
    }

    /// Write a `.latest` pointer for `module` keyed by `dependencies` (used
    /// when a module's cache key depends on extra tactic-only modules beyond
    /// its canonical `delta.dependencies()`, so slice replay and `--only` only
    /// reuse a previous image built over the exact same tactic world).
    pub fn publish_latest(
        &self,
        module: &str,
        dependencies: &ModuleDependencyIdentity,
        key: ModuleCacheKey,
    ) -> Result<(), ModuleCacheError> {
        std::fs::create_dir_all(&self.dir)?;
        let latest = self.latest_path(module, dependencies);
        let temp_latest = temporary_sibling(&latest);
        if let Err(error) = std::fs::write(&temp_latest, key.0)
            .and_then(|()| std::fs::rename(&temp_latest, &latest))
        {
            let _ = std::fs::remove_file(&temp_latest);
            return Err(error.into());
        }
        Ok(())
    }

    /// The newest image of `module` over `dependencies`, under the same
    /// freshness policy as [`Self::load`]; `None` when no image was ever
    /// published for that world or the pointer's target is gone. Its
    /// warnings are attached to the delta so its slices can replay. The
    /// warning spans are not bounded by any source length here: they refer
    /// to the source that image was built from and are relocated before use.
    pub fn load_previous(
        &self,
        module: &str,
        dependencies: &ModuleDependencyIdentity,
        dependency_psi: GlobalCtx,
        freshness: ImageFreshness,
    ) -> Result<Option<LoadedModule>, ModuleCacheError> {
        let pointer = match std::fs::read(self.read_latest_path(module, dependencies)) {
            Ok(bytes) => bytes,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        let Ok(key) = <[u8; 32]>::try_from(pointer.as_slice()) else {
            return Err(ModuleCacheError::Corrupt("module latest-image pointer has the wrong length"));
        };
        let Some(mut loaded) = self.load(ModuleCacheKey(key), dependency_psi, usize::MAX, freshness)? else {
            return Ok(None);
        };
        if loaded.delta.module() != module {
            return Err(ModuleCacheError::Corrupt("module latest-image pointer names another module"));
        }
        loaded.delta = loaded
            .delta
            .with_warnings(loaded.warnings.clone())
            .map_err(ModuleCacheError::Corrupt)?;
        Ok(Some(loaded))
    }

    pub fn interface_hash(delta: &ModuleDelta) -> [u8; 32] {
        projected_interface(delta)
    }

    /// Absence is an ordinary miss, and so — under [`ImageFreshness::Exact`]
    /// — is an image another build wrote. An existing but unusable artifact
    /// is distinguished so callers can report corruption before rebuilding.
    pub fn load(
        &self,
        key: ModuleCacheKey,
        dependency_psi: GlobalCtx,
        source_len: usize,
        freshness: ImageFreshness,
    ) -> Result<Option<LoadedModule>, ModuleCacheError> {
        let (path, from_fallback) = self.read_hmi_path(key);
        let file = match std::fs::File::open(&path) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        // Renew it for the sweep, which evicts the least recently used
        // first. Best-effort, and skipped for read-only fallback entries.
        let file_len = file.metadata().ok().map(|m| m.len());
        if !from_fallback {
            let _ = file.set_modified(std::time::SystemTime::now());
        }
        let max_file = self.limits.max_bytes.saturating_add(HEADER + CHECKSUM);
        // A metadata preflight alone has a TOCTOU hole: the file can grow
        // before the read. Cap the read itself and reject the sentinel byte.
        let init_cap = file_len
            .map_or(0, |n| (n as usize).min(max_file).saturating_add(1));
        let mut bytes = Vec::with_capacity(init_cap);
        file.take(max_file.saturating_add(1) as u64)
            .read_to_end(&mut bytes)?;
        Self::decode(bytes, key, dependency_psi, source_len, freshness, self.limits)
    }

    /// [`Self::load`] of an artifact's bytes, however they were read: a
    /// store without a file system (the WebAssembly session, `crates/web`)
    /// fetches them. Every check `load` makes of a file is made here.
    pub fn decode(
        bytes: Vec<u8>,
        key: ModuleCacheKey,
        dependency_psi: GlobalCtx,
        source_len: usize,
        freshness: ImageFreshness,
        limits: ModuleImageLimits,
    ) -> Result<Option<LoadedModule>, ModuleCacheError> {
        let max_file = limits.max_bytes.saturating_add(HEADER + CHECKSUM);
        if bytes.len() > max_file {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact exceeds the byte limit",
            ));
        }
        if bytes.len() < HEADER + CHECKSUM || &bytes[..8] != MAGIC {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact has an invalid header",
            ));
        }
        if bytes[8..40] != key.0 {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact has the wrong cache key",
            ));
        }
        let mut semantics = [0; 32];
        semantics.copy_from_slice(&bytes[40..72]);
        let semantics = SemanticsIdentity(semantics);
        let stale = match freshness {
            _ if semantics == SemanticsIdentity::current() => None,
            ImageFreshness::Exact => return Ok(None),
            ImageFreshness::AcceptStale => Some(semantics),
        };
        let mut interface_hash = [0; 32];
        interface_hash.copy_from_slice(&bytes[72..104]);
        let semantic_len = u64::from_le_bytes(bytes[104..112].try_into().unwrap());
        let semantic_len = usize::try_from(semantic_len)
            .map_err(|_| ModuleCacheError::Corrupt("module cache artifact length overflows"))?;
        let warning_count = u64::from_le_bytes(bytes[112..120].try_into().unwrap());
        let warning_count = usize::try_from(warning_count)
            .map_err(|_| ModuleCacheError::Corrupt("module warning count overflows"))?;
        if warning_count > limits.max_sequence {
            return Err(ModuleCacheError::Corrupt("module warning count exceeds the limit"));
        }
        let world_len = u64::from_le_bytes(bytes[120..128].try_into().unwrap());
        let refusals = u64::from_le_bytes(bytes[128..136].try_into().unwrap());
        let refusals = usize::try_from(refusals)
            .map_err(|_| ModuleCacheError::Corrupt("module refusal count overflows"))?;
        let world_len = usize::try_from(world_len)
            .map_err(|_| ModuleCacheError::Corrupt("module world record length overflows"))?;
        let semantic_end = HEADER
            .checked_add(semantic_len)
            .ok_or(ModuleCacheError::Corrupt(
                "module cache artifact length overflows",
            ))?;
        let world_end = semantic_end
            .checked_add(world_len)
            .ok_or(ModuleCacheError::Corrupt("module cache artifact length overflows"))?;
        let checksum_at = bytes.len() - CHECKSUM;
        if world_end > checksum_at {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact length does not match",
            ));
        }
        if sha256(&bytes[..checksum_at]) != bytes[checksum_at..] {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact checksum does not match",
            ));
        }
        let mut content = [0u8; 32];
        if stale.is_none() {
            content.copy_from_slice(&bytes[152..184]);
        } else {
            content = sha256(&bytes[HEADER..semantic_end]);
        }
        let (bytes, delta_res) = ModuleDelta::from_image_bytes_slice(
            bytes,
            HEADER..semantic_end,
            dependency_psi,
            limits,
        );
        let delta = delta_res.map_err(ModuleCacheError::Decode)?;
        // When `stale.is_none()` the current build wrote both `interface_hash`
        // and the semantic payload and signed them together under the SHA-256
        // checksum verified above, so re-serializing the interface is
        // redundant. Under `AcceptStale` a different build may project
        // differently, so re-project with this build's own encoder.
        if stale.is_some() {
            interface_hash = projected_interface(&delta);
        }
        let world = match bytes.get(semantic_end) {
            Some(1) if world_len > 0 => {
                Some(WorldRecord::decode(&bytes[semantic_end + 1..world_end], limits)?)
            }
            _ => None,
        };
        let warnings = decode_warnings(
            &bytes[world_end..checksum_at],
            warning_count,
            source_len,
            limits,
        )?;
        Ok(Some(LoadedModule {
            delta,
            warnings,
            stale,
            interface_hash,
            world,
            refusals,
            content,
        }))
    }

    /// Header-only checksum-verified peek for an exact-build image. Returns
    /// `None` on any miss or stale image so callers fall back to full
    /// [`Self::load`]. Callers that accept a non-zero `opened_deps_count`
    /// must include every dependency's full content hash in the replay key.
    pub fn peek_vouched(
        &self,
        key: ModuleCacheKey,
        source_len: usize,
    ) -> Result<Option<VouchedModule>, ModuleCacheError> {
        let (path, from_fallback) = self.read_hmi_path(key);
        let file = match std::fs::File::open(&path) {
            Ok(file) => file,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(e.into()),
        };
        if !from_fallback {
            let _ = file.set_modified(std::time::SystemTime::now());
        }
        let max_file = self.limits.max_bytes.saturating_add(HEADER + CHECKSUM);
        let mut bytes = Vec::new();
        file.take(max_file.saturating_add(1) as u64)
            .read_to_end(&mut bytes)?;
        if bytes.len() > max_file {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact exceeds the byte limit",
            ));
        }
        if bytes.len() < HEADER + CHECKSUM || &bytes[..8] != MAGIC {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact has an invalid header",
            ));
        }
        if bytes[8..40] != key.0 {
            return Err(ModuleCacheError::Corrupt(
                "module cache artifact has the wrong cache key",
            ));
        }
        let mut semantics = [0; 32];
        semantics.copy_from_slice(&bytes[40..72]);
        if SemanticsIdentity(semantics) != SemanticsIdentity::current() {
            return Ok(None);
        }
        let mut interface_hash = [0; 32];
        interface_hash.copy_from_slice(&bytes[72..104]);
        let semantic_len = u64::from_le_bytes(bytes[104..112].try_into().unwrap());
        let semantic_len = usize::try_from(semantic_len)
            .map_err(|_| ModuleCacheError::Corrupt("module cache artifact length overflows"))?;
        let warning_count = u64::from_le_bytes(bytes[112..120].try_into().unwrap());
        let warning_count = usize::try_from(warning_count)
            .map_err(|_| ModuleCacheError::Corrupt("module warning count overflows"))?;
        if warning_count > self.limits.max_sequence {
            return Err(ModuleCacheError::Corrupt("module warning count exceeds the limit"));
        }
        let world_len = u64::from_le_bytes(bytes[120..128].try_into().unwrap());
        let world_len = usize::try_from(world_len)
            .map_err(|_| ModuleCacheError::Corrupt("module world record length overflows"))?;
        let refusals = u64::from_le_bytes(bytes[128..136].try_into().unwrap());
        let refusals = usize::try_from(refusals)
            .map_err(|_| ModuleCacheError::Corrupt("module refusal count overflows"))?;
        let binding_count = u64::from_le_bytes(bytes[136..144].try_into().unwrap());
        let binding_count = usize::try_from(binding_count)
            .map_err(|_| ModuleCacheError::Corrupt("module binding count overflows"))?;
        let opened_deps_count = u64::from_le_bytes(bytes[144..152].try_into().unwrap());
        let opened_deps_count = usize::try_from(opened_deps_count)
            .map_err(|_| ModuleCacheError::Corrupt("module opened-deps count overflows"))?;
        let mut content = [0u8; 32];
        content.copy_from_slice(&bytes[152..184]);
        let semantic_end = HEADER
            .checked_add(semantic_len)
            .ok_or(ModuleCacheError::Corrupt("module cache artifact length overflows"))?;
        let world_end = semantic_end
            .checked_add(world_len)
            .ok_or(ModuleCacheError::Corrupt("module cache artifact length overflows"))?;
        let checksum_at = bytes.len() - CHECKSUM;
        if world_end > checksum_at {
            return Err(ModuleCacheError::Corrupt("module cache artifact length does not match"));
        }
        if sha256(&bytes[..checksum_at]) != bytes[checksum_at..] {
            return Err(ModuleCacheError::Corrupt("module cache artifact checksum does not match"));
        }
        if bytes[HEADER..HEADER + 8] != heather_elab::image_format()[..8] {
            return Ok(None);
        }
        let warnings = decode_warnings(
            &bytes[world_end..checksum_at],
            warning_count,
            source_len,
            self.limits,
        )?;
        Ok(Some(VouchedModule {
            binding_count,
            opened_deps_count,
            interface_hash,
            content,
            warnings,
            refusals,
        }))
    }

    /// Take the build lock for `key`, blocking while another process holds
    /// it: the single flight a miss goes through before elaborating, so that
    /// processes missing the same key at once build it once rather than each
    /// (`issues/testing-architecture.md`: on a fresh store the suite spent
    /// about as much again as the one-each floor on such repeats). The
    /// caller loads again once it holds the lock, since the holder it waited
    /// on has usually just published, and keeps the lock until its own
    /// publication.
    ///
    /// Advisory and best-effort. The lock is an OS file lock, released when
    /// the holder drops it or dies (a test killed at the CPU rail cannot
    /// strand its waiters), and an error taking it is `None`: the caller
    /// builds unlocked, as every caller did before. Correctness never rests
    /// on it — two builders of one key publish the same content by atomic
    /// rename. The lock files stay: unlinking one while another process
    /// waits on it would let a third lock a fresh inode beside it. That is one
    /// empty file per key built; the retention sweep leaves them alone.
    pub fn build_lock(&self, key: ModuleCacheKey) -> Option<std::fs::File> {
        std::fs::create_dir_all(&self.dir).ok()?;
        let path = self.dir.join(format!("{}.lock", hex(&key.0)));
        let file = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(path).ok()?;
        file.lock().ok()?;
        Some(file)
    }

    /// The interface hash an image for `key` records, read from its header
    /// alone: what a planner chains the keys of the modules above it from,
    /// without decoding anything (`docs/infrastructure/module-dag-design.md` §12). `None`
    /// when there is no image this freshness would load, or it records
    /// refusals of another build (which no session replays), or its semantic
    /// section is of an encoding this build does not decode. Otherwise
    /// unchecked: a damaged image is found by the load that follows, which
    /// elaborates the module instead. The format is read because what counts
    /// as built here must be what a load accepts: an image the planner counts
    /// and every load rejects leaves its whole upper closure to the process
    /// that loads it, one module there rebuilt and every key above it moved
    /// (`issues/library-gate-native-tests-fresh-box-rail.md`). The key covers
    /// the format too ([`ModuleCacheKey::for_source`]), so this only meets
    /// an image written at its key with another section.
    pub fn recorded_interface(&self, key: ModuleCacheKey, freshness: ImageFreshness) -> Option<[u8; 32]> {
        let mut file = std::fs::File::open(self.read_hmi_path(key).0).ok()?;
        let mut head = [0u8; HEADER + 8];
        file.read_exact(&mut head).ok()?;
        if &head[..8] != MAGIC || head[8..40] != key.0 || head[HEADER..] != heather_elab::image_format()[..8] {
            return None;
        }
        let current = head[40..72] == SemanticsIdentity::current().0;
        let refusals = u64::from_le_bytes(head[128..136].try_into().unwrap());
        if !current && (freshness == ImageFreshness::Exact || refusals > 0) {
            return None;
        }
        Some(head[72..104].try_into().unwrap())
    }

    /// 192-byte header-only check returning the image's recorded interface hash
    /// only when it matches `freshness` and records zero expected refusals
    /// (`issues/lazy-closure-module-loading.md`).
    pub fn peek_clean_interface(&self, key: ModuleCacheKey, freshness: ImageFreshness) -> Option<[u8; 32]> {
        let mut file = std::fs::File::open(self.read_hmi_path(key).0).ok()?;
        let mut head = [0u8; HEADER + 8];
        file.read_exact(&mut head).ok()?;
        if &head[..8] != MAGIC || head[8..40] != key.0 || head[HEADER..] != heather_elab::image_format()[..8] {
            return None;
        }
        let current = head[40..72] == SemanticsIdentity::current().0;
        let refusals = u64::from_le_bytes(head[128..136].try_into().unwrap());
        if refusals > 0 || (!current && freshness == ImageFreshness::Exact) {
            return None;
        }
        Some(head[72..104].try_into().unwrap())
    }

    /// 192-byte header-only peek for an exact-build image: returns the fields
    /// needed to chain downstream cache keys and defer loading a tactic-only
    /// dependency without reading or hashing its semantic payload. Returns
    /// `None` when no exact-build image exists at `key`, when its format magic
    /// does not match this build, or when it records expected refusals and
    /// `allow_refusals` is false.
    pub fn peek_header(&self, key: ModuleCacheKey, allow_refusals: bool) -> Option<ImageHeader> {
        let mut file = std::fs::File::open(self.read_hmi_path(key).0).ok()?;
        let mut head = [0u8; HEADER + 8];
        file.read_exact(&mut head).ok()?;
        if &head[..8] != MAGIC
            || head[8..40] != key.0
            || head[40..72] != SemanticsIdentity::current().0
            || head[HEADER..] != heather_elab::image_format()[..8]
        {
            return None;
        }
        let refusals = usize::try_from(u64::from_le_bytes(head[128..136].try_into().unwrap())).ok()?;
        if refusals > 0 && !allow_refusals {
            return None;
        }
        let binding_count = usize::try_from(u64::from_le_bytes(head[136..144].try_into().unwrap())).ok()?;
        let opened_deps_count = usize::try_from(u64::from_le_bytes(head[144..152].try_into().unwrap())).ok()?;
        let mut interface_hash = [0u8; 32];
        interface_hash.copy_from_slice(&head[72..104]);
        let mut content = [0u8; 32];
        content.copy_from_slice(&head[152..184]);
        let _ = file.set_modified(std::time::SystemTime::now());
        Some(ImageHeader {
            interface_hash,
            binding_count,
            opened_deps_count,
            refusals,
            content,
        })
    }

    /// Whether another process is building `key` now: no image yet, and its
    /// build lock is held. A scheduler sets such a module aside and checks
    /// another whose imports it has, rather than wait
    /// (`docs/infrastructure/module-dag-design.md` §7). Advisory, like the lock: `false`
    /// when it cannot tell.
    pub fn being_built(&self, key: ModuleCacheKey) -> bool {
        if self.read_hmi_path(key).0.exists() {
            return false;
        }
        let path = self.dir.join(format!("{}.lock", hex(&key.0)));
        let Ok(file) = std::fs::OpenOptions::new().write(true).open(path) else { return false };
        matches!(file.try_lock(), Err(std::fs::TryLockError::WouldBlock))
    }

    /// Publish through a unique temporary sibling and atomic rename. Leaving
    /// a temporary file after a crash is harmless: readers name only the
    /// content-addressed final path.
    pub fn publish(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
    ) -> Result<[u8; 32], ModuleCacheError> {
        self.publish_as(key, delta, warnings, SemanticsIdentity::current())
    }

    /// [`Self::publish`] on behalf of another build. Tests use it to stage the
    /// image a previous compiler would have left behind; nothing else should.
    pub fn publish_as(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
        semantics: SemanticsIdentity,
    ) -> Result<[u8; 32], ModuleCacheError> {
        self.publish_world(key, delta, warnings, semantics, None)
    }

    /// [`Self::publish_as`] with the module's world record and source key,
    /// so a later run over another world can find the image by its source and
    /// move it (`docs/infrastructure/module-interface-cutoff-design.md` §2). The source
    /// pointer is written only with a record: an image without one cannot be
    /// moved.
    pub fn publish_world(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
        semantics: SemanticsIdentity,
        world: Option<(SourceKey, &WorldRecord)>,
    ) -> Result<[u8; 32], ModuleCacheError> {
        self.publish_refused_with_content(key, delta, warnings, semantics, world, 0)
            .map(|(iface, _)| iface)
    }

    /// Like [`Self::publish_world`], also returning the SHA-256 content hash
    /// of the encoded semantic bytes so callers can record a whole-replay
    /// voucher immediately without re-hashing.
    pub fn publish_world_with_content(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
        semantics: SemanticsIdentity,
        world: Option<(SourceKey, &WorldRecord)>,
    ) -> Result<([u8; 32], [u8; 32]), ModuleCacheError> {
        self.publish_refused_with_content(key, delta, warnings, semantics, world, 0)
    }

    /// [`Self::publish_world`] for a module `refusals` of whose declarations
    /// were refused as its directives say: `delta` is the rest of it.
    pub fn publish_refused(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
        semantics: SemanticsIdentity,
        world: Option<(SourceKey, &WorldRecord)>,
        refusals: usize,
    ) -> Result<[u8; 32], ModuleCacheError> {
        self.publish_refused_with_content(key, delta, warnings, semantics, world, refusals)
            .map(|(iface, _)| iface)
    }

    pub fn publish_refused_with_content(
        &self,
        key: ModuleCacheKey,
        delta: &ModuleDelta,
        warnings: &[Warning],
        semantics: SemanticsIdentity,
        world: Option<(SourceKey, &WorldRecord)>,
        refusals: usize,
    ) -> Result<([u8; 32], [u8; 32]), ModuleCacheError> {
        let (semantic, nodes) = delta.to_image();
        if nodes > self.limits.max_nodes {
            self.note_refusal(
                delta.module(),
                delta.dependencies(),
                Some(ImageRefusal::Nodes { nodes, limit: self.limits.max_nodes }),
            );
            return Err(ModuleCacheError::OverBudget { nodes, limit: self.limits.max_nodes });
        }
        if semantic.len() > self.limits.max_bytes {
            self.note_refusal(
                delta.module(),
                delta.dependencies(),
                Some(ImageRefusal::Bytes {
                    bytes: semantic.len() as u64,
                    limit: self.limits.max_bytes as u64,
                }),
            );
            return Err(ModuleCacheError::Corrupt(
                "semantic image exceeds the byte limit",
            ));
        }
        let interface_hash = projected_interface(delta);
        let content_hash = sha256(&semantic);
        if warnings.len() > self.limits.max_sequence {
            return Err(ModuleCacheError::Corrupt("module warning count exceeds the limit"));
        }
        let mut record = Vec::new();
        if let Some((_, world)) = world {
            record.push(1);
            world.encode(&mut record);
        }
        let mut bytes = Vec::with_capacity(HEADER + semantic.len() + record.len() + CHECKSUM);
        bytes.extend_from_slice(MAGIC);
        bytes.extend_from_slice(&key.0);
        bytes.extend_from_slice(&semantics.0);
        bytes.extend_from_slice(&interface_hash);
        bytes.extend_from_slice(&(semantic.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(warnings.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(record.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(refusals as u64).to_le_bytes());
        bytes.extend_from_slice(&(delta.binding_count() as u64).to_le_bytes());
        bytes.extend_from_slice(&(delta.opened_dependencies_count() as u64).to_le_bytes());
        bytes.extend_from_slice(&content_hash);
        bytes.extend_from_slice(&semantic);
        bytes.extend_from_slice(&record);
        encode_warnings(&mut bytes, warnings, self.limits)?;
        if bytes.len() > HEADER.saturating_add(self.limits.max_bytes) {
            return Err(ModuleCacheError::Corrupt("module cache artifact exceeds the byte limit"));
        }
        let checksum = sha256(&bytes);
        bytes.extend_from_slice(&checksum);

        std::fs::create_dir_all(&self.dir)?;
        let final_path = self.path(key);
        let temp_path = temporary_sibling(&final_path);
        if let Err(error) = std::fs::write(&temp_path, bytes)
            .and_then(|()| std::fs::rename(&temp_path, &final_path))
        {
            let _ = std::fs::remove_file(&temp_path);
            return Err(error.into());
        }
        // The newest-image pointer, last: a reader that finds it finds the
        // image. Losing the pointer costs one un-sliced edit check, never a
        // wrong answer.
        let latest = self.latest_path(delta.module(), delta.dependencies());
        let temp_latest = temporary_sibling(&latest);
        if let Err(error) = std::fs::write(&temp_latest, key.0)
            .and_then(|()| std::fs::rename(&temp_latest, &latest))
        {
            let _ = std::fs::remove_file(&temp_latest);
            return Err(error.into());
        }
        // The source pointer, for a relocation from another world. Best
        // effort like the rest: a lost pointer is one more elaboration.
        if let Some((source, _)) = world {
            let pointer = self.source_path(source);
            let temp = temporary_sibling(&pointer);
            if std::fs::write(&temp, key.0).and_then(|()| std::fs::rename(&temp, &pointer)).is_err() {
                let _ = std::fs::remove_file(&temp);
            }
        }
        // A world that now has a pointer has no refusal: an image that fits
        // must not leave a stale marker behind to mislead the next `--only`.
        self.note_refusal(delta.module(), delta.dependencies(), None);
        self.sweep();
        Ok((interface_hash, content_hash))
    }
}

pub(crate) fn encode_warnings(
    out: &mut Vec<u8>,
    warnings: &[Warning],
    limits: ModuleImageLimits,
) -> Result<(), ModuleCacheError> {
    for warning in warnings {
        out.push(match warning.lint {
            Lint::UnreachableMatchArm => 0,
            Lint::MatchFunctionApplication => 1,
            Lint::StdlibUnicodeSpelling => 3,
            Lint::NestedCall => 4,
            Lint::UnusedPatternBinder => 5,
            Lint::OperatorFallback => 6,
            Lint::RedundantMatchMotive => 7,
            Lint::ManualListConstruction => 8,
            Lint::RecursionByMeasure => 9,
            Lint::InexactLiteral => 10,
            Lint::TacticReport => 11,
            Lint::RecursionMeaning => 12,
            Lint::NumeralDefaultCarrier => 13,
            Lint::RedundantFalseElim => 14,
            Lint::NestedRewrite => 15,
            Lint::JRewrite => 16,
            Lint::RedundantCongFn => 17,
            Lint::RedundantEqCombinator => 18,
            Lint::RedundantMatchConvoy => 19,
            Lint::UnusedImport => 20,
        });
        put_warning_string(out, &warning.msg, limits)?;
        put_span(out, warning.span);
        match &warning.fix {
            None => out.push(0),
            Some(fix) => {
                out.push(1);
                put_span(out, fix.span);
                put_warning_string(out, &fix.replacement, limits)?;
            }
        }
    }
    Ok(())
}

fn put_warning_string(
    out: &mut Vec<u8>,
    value: &str,
    limits: ModuleImageLimits,
) -> Result<(), ModuleCacheError> {
    if value.len() > limits.max_string_bytes {
        return Err(ModuleCacheError::Corrupt("module warning string exceeds the limit"));
    }
    out.extend_from_slice(&(value.len() as u64).to_le_bytes());
    out.extend_from_slice(value.as_bytes());
    Ok(())
}

fn put_span(out: &mut Vec<u8>, span: Span) {
    out.extend_from_slice(&(span.start as u64).to_le_bytes());
    out.extend_from_slice(&(span.end as u64).to_le_bytes());
}

pub(crate) fn decode_warnings(
    bytes: &[u8],
    count: usize,
    source_len: usize,
    limits: ModuleImageLimits,
) -> Result<Vec<Warning>, ModuleCacheError> {
    let mut reader = WarningReader { bytes, at: 0, source_len, limits };
    let mut warnings = Vec::with_capacity(count);
    for _ in 0..count {
        let lint = match reader.byte()? {
            0 => Lint::UnreachableMatchArm,
            1 => Lint::MatchFunctionApplication,
            3 => Lint::StdlibUnicodeSpelling,
            4 => Lint::NestedCall,
            5 => Lint::UnusedPatternBinder,
            6 => Lint::OperatorFallback,
            7 => Lint::RedundantMatchMotive,
            8 => Lint::ManualListConstruction,
            9 => Lint::RecursionByMeasure,
            10 => Lint::InexactLiteral,
            11 => Lint::TacticReport,
            12 => Lint::RecursionMeaning,
            13 => Lint::NumeralDefaultCarrier,
            14 => Lint::RedundantFalseElim,
            15 => Lint::NestedRewrite,
            16 => Lint::JRewrite,
            17 => Lint::RedundantCongFn,
            18 => Lint::RedundantEqCombinator,
            19 => Lint::RedundantMatchConvoy,
            20 => Lint::UnusedImport,
            _ => return Err(ModuleCacheError::Corrupt("module warning has an invalid lint tag")),
        };
        let msg = reader.string()?;
        let span = reader.span()?;
        let fix = match reader.byte()? {
            0 => None,
            1 => Some(LintFix { span: reader.span()?, replacement: reader.string()? }),
            _ => return Err(ModuleCacheError::Corrupt("module warning has an invalid fix tag")),
        };
        warnings.push(Warning { lint, msg, span, fix });
    }
    if reader.at != bytes.len() {
        return Err(ModuleCacheError::Corrupt("module warning payload has trailing bytes"));
    }
    Ok(warnings)
}

struct WarningReader<'a> {
    bytes: &'a [u8],
    at: usize,
    source_len: usize,
    limits: ModuleImageLimits,
}

impl WarningReader<'_> {
    fn take(&mut self, len: usize) -> Result<&[u8], ModuleCacheError> {
        let end = self
            .at
            .checked_add(len)
            .filter(|end| *end <= self.bytes.len())
            .ok_or(ModuleCacheError::Corrupt("module warning payload is truncated"))?;
        let value = &self.bytes[self.at..end];
        self.at = end;
        Ok(value)
    }

    fn byte(&mut self) -> Result<u8, ModuleCacheError> {
        Ok(self.take(1)?[0])
    }

    fn usize(&mut self) -> Result<usize, ModuleCacheError> {
        let value = u64::from_le_bytes(self.take(8)?.try_into().unwrap());
        usize::try_from(value)
            .map_err(|_| ModuleCacheError::Corrupt("module warning integer overflows"))
    }

    fn string(&mut self) -> Result<String, ModuleCacheError> {
        let len = self.usize()?;
        if len > self.limits.max_string_bytes {
            return Err(ModuleCacheError::Corrupt("module warning string exceeds the limit"));
        }
        let bytes = self.take(len)?;
        let value = std::str::from_utf8(bytes)
            .map_err(|_| ModuleCacheError::Corrupt("module warning string is not UTF-8"))?;
        Ok(value.to_string())
    }

    fn span(&mut self) -> Result<Span, ModuleCacheError> {
        let start = self.usize()?;
        let end = self.usize()?;
        if start > end || end > self.source_len {
            return Err(ModuleCacheError::Corrupt("module warning span is outside its source"));
        }
        Ok(Span { start, end })
    }
}

fn projected_interface(delta: &ModuleDelta) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(DOMAIN_INTERFACE);
    h.update(&delta.to_interface_bytes());
    h.finish()
}

fn temporary_sibling(path: &Path) -> PathBuf {
    let id = TEMP_ID.fetch_add(1, Ordering::Relaxed);
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("module.hmi");
    path.with_file_name(format!(".{name}.{}.{}.tmp", std::process::id(), id))
}
