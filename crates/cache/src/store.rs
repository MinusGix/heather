//! The on-disk cache file (`docs/infrastructure/cache-v1-design.md` §8).
//!
//! One tab-separated text file per store, inspectable with `cat` and `grep`,
//! because the first question anyone asks of a cache is "what does it think it
//! knows". The file holds one **section per kernel** that has written to it
//! (`issues/verdict-store-one-kernel.md`), most recently used first:
//!
//! ```text
//! heather-cache	4
//! kernel	<64 hex fingerprint>	<last used, unix seconds>	<64 hex checksum>
//! ok	<64 hex check key>	<64 hex interface hash>	<name>
//! …
//! kernel	<another kernel's fingerprint>	<last used>	<checksum>
//! ok	…
//! ```
//!
//! A reader believes only its own kernel's section; the others are carried
//! through its save untouched, so checkouts with different kernels sharing a
//! store through `HEATHER_CACHE_DIR` keep each other's verdicts instead of
//! wiping them. A section leaves the file by **age** — unused for
//! [`MAX_AGE_SECS`], or beyond the [`MAX_KERNELS`] most recently used — never
//! because some other kernel saved last. Trust is unchanged: a verdict is only
//! ever accepted under the kernel that recorded it.
//!
//! Two properties the format buys deliberately. **Extra fields are ignored by
//! the reader**, which is the room rung 2 needs: a replay trace lands as a
//! fifth column that an older reader skips, so attaching one is not a format
//! break. And **the verdict is a column**, not implied, so a recorded failure
//! is possible later without one either.
//!
//! What the checksum is and is not: integrity against accident — truncation, a
//! bit flip, a half-written file — checked on load, per section, over its
//! entry lines. It is not a defence against an adversary, who can recompute
//! it. Rung 1's trusted base is "the OS gave us a file nobody tampered with";
//! §6 of the design says so plainly rather than implying more.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::merkle::Hash;
use crate::sha256::{hex, unhex};

/// The format version. Bumped when the *file* shape changes **or when the
/// keys in it stop meaning what they meant** — the kernel fingerprint covers
/// only a changed kernel, and the hashing scheme is ours, not the kernel's.
///
/// `2`: the structural hash walker replaced the rendering-and-rewrite path
/// (`docs/infrastructure/cache-v1-design.md` §12). Every key moved, so every v1 entry is a
/// lie about a declaration it no longer describes. The two would in fact never
/// collide — the domain strings bumped with them — but a silently unmatchable
/// entry is a cache that quietly does nothing, and the version line makes it
/// say so instead.
///
/// `3`: levels are canonical and hashed as their normal form
/// (`issues/kernel-compact-level.md`); the domain strings bumped with it.
///
/// `4`: one section per kernel (`issues/verdict-store-one-kernel.md`). Only
/// the file's *shape* moved — every key still means what it meant at `3` — so
/// a `3` file is still read ([`LEGACY_FORMAT`]): its one kernel becomes one
/// section, and the first save rewrites it at `4`. That keeps the bump from
/// costing every shared store a cold run.
pub const FORMAT: &str = "4";

/// The single-kernel layout before sections: a `kernel-semantics` line and a
/// `checksum` line under the header, then the entries. Read, never written.
pub const LEGACY_FORMAT: &str = "3";

/// A kernel's section is dropped by the next save when no run of that kernel
/// has saved (or refreshed its stamp) for this long. Long enough that a
/// worktree left alone for a week comes back warm; short enough that old
/// kernels do not bloat the shared store.
pub const MAX_AGE_SECS: u64 = 7 * 24 * 60 * 60;

/// At most this many kernels' sections are kept, the most recently used. A
/// bound on the file whatever the clock says.
pub const MAX_KERNELS: usize = 4;

/// A loaded section's stamp is refreshed by a save once it is this old, even
/// when the run recorded nothing new: a kernel whose every declaration hits
/// is in use, and must not age out for being fully warm.
pub const REFRESH_SECS: u64 = 24 * 60 * 60;

/// A save whose base file is at least this large appends a journal file
/// ([`JOURNAL`]) holding only the entries it added, instead of rewriting the
/// base. The base of a shared test store holds every kernel's section of the
/// last month (over a hundred megabytes, most of it other kernels'), and the
/// library gate's build workers save after every module: rewriting it each
/// time more than doubled the gate's CPU
/// (`issues/verdict-store-append-only-saves.md`). A small store is still
/// rewritten whole, which keeps it one file to `cat`.
pub const JOURNAL_ABOVE_BYTES: u64 = 1 << 20;

/// Once a store's journal holds this many files, the save that finds them
/// folds them into the base (one rewrite per this many saves).
pub const COMPACT_AT_FILES: usize = 64;

/// Also fold the journal into the base (and refresh the binary sidecar index)
/// once the journal's total size reaches this byte threshold, so large cold
/// bursts do not leave megabytes of unindexed `.tsv` journals to re-parse on
/// every subsequent CLI startup.
pub const COMPACT_AT_BYTES: u64 = 2 << 20;

/// The directory beside [`FILE`] holding journal files: each one a whole cache
/// file of [`FORMAT`] with one section, the entries one save added. A reader
/// believes a journal section exactly as it would the base's (its kernel,
/// its checksum); a damaged journal file is that file's entries missed and
/// is dropped by the next compaction.
pub const JOURNAL: &str = "entries-v1.d";

/// The file within the cache directory.
///
/// **Deliberately not renamed with the format bump.** A new filename would
/// leave the old file sitting unread and the run would look like a first run;
/// keeping the path is what routes a stale file through `parse` and turns the
/// bump into the message "the cache file is format 1, this build writes 4".
/// The version lives in the header, and the `v1` in the name is a fossil.
pub const FILE: &str = "entries-v1.tsv";

/// Verified binary key-only sidecar index beside [`FILE`], built when the base
/// file is at least [`JOURNAL_ABOVE_BYTES`]. Lets processes load a large store
/// in milliseconds without allocating a 100+ MB text buffer or hundreds of
/// thousands of per-entry `Box<str>` names. Always validated against
/// `entries-v1.tsv`'s size, mtime, inode, and its own SHA-256 checksums; on
/// any mismatch, transparently falls back to `entries-v1.tsv`.
pub const INDEX_FILE: &str = "entries-v1.idx";
const INDEX_MAGIC: &[u8; 8] = b"HTHIDX\0\x01";

/// One recorded verdict. Keyed by check key; the rest is metadata.
#[derive(Clone, PartialEq, Eq)]
pub struct Entry {
    pub iface: Hash,
    /// Human-facing only. Identity is the key (Unison's rule: names are
    /// metadata over hashes).
    pub name: Box<str>,
}

/// A loaded (or fresh) cache: this kernel's section of the file.
pub struct Store {
    pub dir: PathBuf,
    /// Ordered by key bytes (identical to lowercase hex order), so the written
    /// file is a deterministic function of its contents without heap-allocating
    /// a 64-byte hex String per key. For large base stores loaded through
    /// [`INDEX_FILE`], holds only journal / newly added entries while base keys
    /// live compactly in `base_keys`.
    pub entries: BTreeMap<Hash, Entry>,
    /// Sorted, deduplicated verdict keys loaded from a large base file
    /// (`>= JOURNAL_ABOVE_BYTES`). Empty for small stores.
    base_keys: Vec<Hash>,
    /// Sorted, deduplicated verdict keys loaded from an optional read-only
    /// toolchain cache layer (`<exe>/../share/heather/cache`). Consulted by
    /// [`Store::contains`], never written back to disk.
    readonly_keys: Vec<Hash>,
    pub dirty: bool,
    /// The loaded section's last-used stamp (unix seconds), when there was
    /// one: what [`Store::wants_save`] reads to keep a warm kernel from
    /// ageing out.
    pub used: Option<u64>,
    /// True when the base file held more than [`MAX_KERNELS`] sections on load,
    /// so the next save compacts and prunes stale sections immediately.
    pub needs_prune: bool,
    /// The keys inserted since the last save: what a journal save writes.
    /// Behind a lock because a save takes `&self` (the build worker saves
    /// after every module and keeps the store).
    fresh: std::sync::Mutex<std::collections::BTreeSet<Hash>>,
}

/// Why a cache file was not usable. Every variant ends the same way — this
/// run starts with no verdicts and is a full check — but the *reason* is
/// printed, because "the cache silently did nothing" is the failure this
/// design is least able to afford.
pub enum Rejected {
    /// No file. Not an error and not reported: a first run.
    Absent,
    /// The file holds sections for other kernels and none for this one. The
    /// loud, expected one. Those sections are kept for their kernels.
    KernelChanged { entries: usize, kernels: usize },
    /// The file, or this kernel's section of it, is damaged. A save rewrites
    /// it.
    Malformed(String),
}

impl Rejected {
    pub fn message(&self) -> Option<String> {
        match self {
            Rejected::Absent => None,
            Rejected::KernelChanged { entries, kernels } => Some(format!(
                "cache: kernel semantics changed — none of these {entries} entries \
                 ({kernels} other kernel{}) were written by this one; they are kept for \
                 their own kernels, this run is a full check",
                if *kernels == 1 { "" } else { "s" }
            )),
            Rejected::Malformed(why) => Some(format!(
                "cache: {why} — discarding, this run is a full check"
            )),
        }
    }
}

/// The clock sections age by. A clock before the epoch reads as 0, which only
/// ever keeps sections longer.
pub fn now_secs() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_secs())
}

impl Store {
    pub fn empty(dir: PathBuf) -> Store {
        Store {
            dir,
            entries: BTreeMap::new(),
            base_keys: Vec::new(),
            readonly_keys: Vec::new(),
            dirty: false,
            used: None,
            needs_prune: false,
            fresh: Default::default(),
        }
    }

    pub fn journal(dir: &Path) -> PathBuf {
        dir.join(JOURNAL)
    }

    pub fn path(dir: &Path) -> PathBuf {
        dir.join(FILE)
    }

    pub fn index_path(dir: &Path) -> PathBuf {
        dir.join(INDEX_FILE)
    }

    pub fn len(&self) -> usize {
        if self.base_keys.is_empty() {
            return self.entries.len();
        }
        let extra = self
            .entries
            .keys()
            .filter(|k| self.base_keys.binary_search(k).is_err())
            .count();
        self.base_keys.len() + extra
    }

    pub fn is_empty(&self) -> bool {
        self.base_keys.is_empty() && self.entries.is_empty()
    }

    pub fn all_keys(&self) -> Vec<Hash> {
        if self.base_keys.is_empty() {
            return self.entries.keys().copied().collect();
        }
        let mut out = Vec::with_capacity(self.base_keys.len() + self.entries.len());
        let mut bi = 0;
        let mut ei = self.entries.keys().copied().peekable();
        while bi < self.base_keys.len() {
            let bk = self.base_keys[bi];
            match ei.peek().copied() {
                Some(ek) if ek < bk => {
                    out.push(ek);
                    ei.next();
                }
                Some(ek) if ek == bk => {
                    out.push(bk);
                    bi += 1;
                    ei.next();
                }
                _ => {
                    out.push(bk);
                    bi += 1;
                }
            }
        }
        out.extend(ei);
        out
    }

    pub fn recorded_entries(&self, kernel_semantics: &str) -> BTreeMap<Hash, Entry> {
        if self.base_keys.is_empty() {
            return self.entries.clone();
        }
        let mut out = match std::fs::read_to_string(Store::path(&self.dir)) {
            Ok(text) => parse(&text)
                .ok()
                .and_then(|sections| {
                    sections
                        .into_iter()
                        .find(|s| s.kernel == kernel_semantics)
                        .and_then(|s| s.entries().ok())
                })
                .unwrap_or_default(),
            Err(_) => BTreeMap::new(),
        };
        for (k, e) in &self.entries {
            out.entry(*k).or_insert_with(|| e.clone());
        }
        out
    }

    pub fn merge_from(&mut self, other: Store) {
        if !other.base_keys.is_empty() {
            if self.base_keys.is_empty() {
                self.base_keys = other.base_keys;
            } else {
                self.base_keys.extend(other.base_keys);
                self.base_keys.sort_unstable();
                self.base_keys.dedup();
            }
        }
        for (k, e) in other.entries {
            self.entries.entry(k).or_insert(e);
        }
        self.used = self.used.max(other.used);
    }

    /// Read only the journal files under `dir` for `kernel_semantics`. Lets a
    /// long-lived resident daemon pick up verdicts appended by external
    /// processes (e.g. `--build-worker`) without re-reading a large base file
    /// or discarding its in-memory Merkle world prefixes.
    pub fn load_journal_entries(dir: &Path, kernel_semantics: &str) -> (BTreeMap<Hash, Entry>, Option<u64>) {
        let journal = read_journal(dir);
        let mut extra: BTreeMap<Hash, Entry> = BTreeMap::new();
        let mut extra_used: Option<u64> = None;
        for (_, text) in &journal {
            let Ok(sections) = parse(text) else { continue };
            for s in sections {
                if s.kernel == kernel_semantics && let Ok(entries) = s.entries() {
                    extra.extend(entries);
                    extra_used = extra_used.max(s.used);
                }
            }
        }
        (extra, extra_used)
    }

    /// Load `kernel_semantics`'s section of `dir`'s cache, or say why there
    /// is none to trust: the base file's section, then every journal file's
    /// section for the same kernel ([`JOURNAL`]).
    pub fn load(dir: PathBuf, kernel_semantics: &str) -> Result<Store, (Store, Rejected)> {
        let base = Store::load_base(&dir, kernel_semantics);
        let journal = read_journal(&dir);
        let mut extra: BTreeMap<Hash, Entry> = BTreeMap::new();
        let mut extra_used: Option<u64> = None;
        let mut other_kernels = std::collections::BTreeSet::new();
        let mut other_entries = 0;
        for (_, text) in &journal {
            let Ok(sections) = parse(text) else { continue };
            for s in sections {
                if s.kernel != kernel_semantics {
                    other_kernels.insert(s.kernel.to_string());
                    other_entries += s.line_count();
                    continue;
                }
                if let Ok(entries) = s.entries() {
                    extra.extend(entries);
                    extra_used = extra_used.max(s.used);
                }
            }
        }
        match base {
            Ok(mut store) => {
                store.entries.extend(extra);
                store.used = store.used.max(extra_used);
                Ok(store)
            }
            // The base has nothing of this kernel's, but its journal does:
            // a kernel whose saves have all been journal files so far.
            Err((mut store, Rejected::Absent | Rejected::KernelChanged { .. })) if extra_used.is_some() => {
                store.entries = extra;
                store.used = extra_used;
                Ok(store)
            }
            Err((store, Rejected::KernelChanged { entries, kernels })) => {
                Err((store, Rejected::KernelChanged { entries: entries + other_entries, kernels: kernels.max(other_kernels.len()) }))
            }
            Err((store, Rejected::Absent)) if !other_kernels.is_empty() => {
                Err((store, Rejected::KernelChanged { entries: other_entries, kernels: other_kernels.len() }))
            }
            Err(e) => Err(e),
        }
    }

    /// The base file's section for `kernel_semantics`.
    fn load_base(dir: &Path, kernel_semantics: &str) -> Result<Store, (Store, Rejected)> {
        let dir = dir.to_path_buf();
        let path = Store::path(&dir);
        let meta = match std::fs::metadata(&path) {
            Ok(m) => m,
            Err(_) => return Err((Store::empty(dir), Rejected::Absent)),
        };
        let large = meta.len() >= JOURNAL_ABOVE_BYTES;
        if large
            && let Some(indexed) = load_from_index(&dir, &meta, kernel_semantics)
        {
            return indexed;
        }
        let text = match std::fs::read_to_string(&path) {
            Ok(t) => t,
            Err(_) => return Err((Store::empty(dir), Rejected::Absent)),
        };
        let sections = match parse(&text) {
            Ok(s) => s,
            Err(r) => return Err((Store::empty(dir), r)),
        };
        let needs_prune = sections.len() > MAX_KERNELS;
        if large {
            return build_index_and_load(dir, &meta, &sections, kernel_semantics, needs_prune);
        }
        let Some(mine) = sections.iter().find(|s| s.kernel == kernel_semantics) else {
            let entries = sections.iter().map(Section::line_count).sum();
            let kernels = sections.len();
            let mut empty = Store::empty(dir);
            empty.needs_prune = needs_prune;
            return Err((empty, Rejected::KernelChanged { entries, kernels }));
        };
        // Only this kernel's section is verified entry by entry: another
        // kernel's damage is that kernel's miss (and is dropped by the next
        // save), never this reader's.
        match mine.entries() {
            Ok(entries) => Ok(Store {
                dir,
                entries,
                base_keys: Vec::new(),
                readonly_keys: Vec::new(),
                dirty: false,
                used: mine.used,
                needs_prune,
                fresh: Default::default(),
            }),
            Err(r) => Err((Store::empty(dir), r)),
        }
    }

    pub fn insert(&mut self, key: Hash, iface: Hash, name: &str) {
        if self.contains(&key) {
            return;
        }
        self.entries.insert(key, Entry { iface, name: name.into() });
        self.fresh.get_mut().unwrap_or_else(|e| e.into_inner()).insert(key);
        self.dirty = true;
    }

    pub fn contains(&self, key: &Hash) -> bool {
        if self.entries.contains_key(key) || self.base_keys.binary_search(key).is_ok() {
            crate::record_primary_hit();
            return true;
        }
        if self.readonly_keys.binary_search(key).is_ok() {
            crate::record_readonly_hit();
            return true;
        }
        false
    }

    /// Merge verdict keys from a read-only fallback store (such as a shipped
    /// `<exe>/../share/heather/cache`) matching `kernel_semantics`. Never
    /// modifies `dir` and never writes those keys into the writable base file.
    pub fn add_readonly_from(&mut self, dir: &Path, kernel_semantics: &str) {
        if let Ok(other) = Store::load(dir.to_path_buf(), kernel_semantics) {
            let mut keys = other.all_keys();
            if keys.is_empty() {
                return;
            }
            if self.readonly_keys.is_empty() {
                keys.sort_unstable();
                keys.dedup();
                self.readonly_keys = keys;
            } else {
                self.readonly_keys.extend(keys);
                self.readonly_keys.sort_unstable();
                self.readonly_keys.dedup();
            }
        }
    }

    /// Whether a save at `now` would change anything worth writing: new
    /// entries, or a loaded section whose stamp is old enough that it should
    /// be refreshed before it ages out ([`REFRESH_SECS`]).
    pub fn wants_save(&self, now: u64) -> bool {
        self.dirty || self.used.is_some_and(|used| now.saturating_sub(used) >= REFRESH_SECS)
    }

    /// Record that the store's dirty entries and timestamp have been flushed to
    /// disk so a long-lived resident process does not rewrite the same file on
    /// subsequent read-only requests.
    pub fn mark_saved(&mut self, now: u64) {
        self.dirty = false;
        self.needs_prune = false;
        self.used = Some(now);
    }

    /// Write the file at the current time. See [`Store::save_at`].
    pub fn save(&self, kernel_semantics: &str) -> std::io::Result<()> {
        self.save_at(kernel_semantics, now_secs())
    }

    /// Record this run's verdicts. When the base file is large
    /// ([`JOURNAL_ABOVE_BYTES`]) and this kernel's stamp is not due a
    /// refresh, only the entries added since the last save are written, as a
    /// journal file; otherwise the base is rewritten whole
    /// ([`Store::rewrite_at`]), folding the journal in.
    pub fn save_at(&self, kernel_semantics: &str, now: u64) -> std::io::Result<()> {
        self.save_with(kernel_semantics, now, JOURNAL_ABOVE_BYTES)
    }

    /// [`Store::save_at`] with the journal threshold given: tests use a small
    /// one so a handful of entries exercises the journal.
    pub fn save_with(&self, kernel_semantics: &str, now: u64, journal_above: u64) -> std::io::Result<()> {
        let stamp_due = self.used.is_some_and(|used| now.saturating_sub(used) >= REFRESH_SECS);
        let base_len = std::fs::metadata(Store::path(&self.dir)).map_or(0, |m| m.len());
        if stamp_due || self.needs_prune || base_len < journal_above {
            return self.rewrite_at(kernel_semantics, now);
        }
        self.append(kernel_semantics, now)?;
        let (mut files, mut journal_bytes) = (0usize, 0u64);
        if let Ok(dir) = std::fs::read_dir(Store::journal(&self.dir)) {
            for entry in dir.filter_map(Result::ok) {
                if entry.path().extension().is_some_and(|x| x == "tsv") {
                    files += 1;
                    journal_bytes = journal_bytes.saturating_add(entry.metadata().map_or(0, |m| m.len()));
                }
            }
        }
        if files >= COMPACT_AT_FILES || journal_bytes >= COMPACT_AT_BYTES {
            self.rewrite_at(kernel_semantics, now)?;
        }
        Ok(())
    }

    /// Write the entries added since the last save as one journal file.
    fn append(&self, kernel_semantics: &str, now: u64) -> std::io::Result<()> {
        let fresh: Vec<Hash> = std::mem::take(&mut *self.fresh.lock().unwrap_or_else(|e| e.into_inner())).into_iter().collect();
        if fresh.is_empty() {
            return Ok(());
        }
        let entries: BTreeMap<Hash, Entry> =
            fresh.iter().filter_map(|k| self.entries.get(k).map(|e| (*k, e.clone()))).collect();
        let body = body(&entries);
        let sum = hex(&crate::sha256::sha256(body.as_bytes()));
        let text = format!("heather-cache\t{FORMAT}\nkernel\t{kernel_semantics}\t{now}\t{sum}\n{body}");
        let journal = Store::journal(&self.dir);
        std::fs::create_dir_all(&journal)?;
        let name = unique_name();
        let tmp = journal.join(format!("{name}.tmp"));
        std::fs::write(&tmp, text)?;
        std::fs::rename(&tmp, journal.join(format!("{name}.tsv")))
    }

    /// Write the whole base file, this kernel's section stamped `now`, with
    /// every journal file folded in and then removed. One compaction at a
    /// time (a lock file in the journal directory); a save that finds one
    /// running leaves its entries in the journal for the next.
    pub fn rewrite_at(&self, kernel_semantics: &str, now: u64) -> std::io::Result<()> {
        std::fs::create_dir_all(&self.dir)?;
        let journal_dir = Store::journal(&self.dir);
        let _lock = if journal_dir.is_dir() {
            let lock = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(journal_dir.join(".compact.lock"))?;
            match lock.try_lock() {
                Ok(()) => Some(lock),
                Err(std::fs::TryLockError::WouldBlock) => {
                    // Another process is compacting; this save's entries go
                    // to the journal instead.
                    return self.append(kernel_semantics, now);
                }
                Err(std::fs::TryLockError::Error(e)) => return Err(e),
            }
        } else {
            None
        };
        // Several processes may share one cache directory (the native test
        // binaries run side by side against `target/cli-check-images`, and
        // several checkouts may share one through `HEATHER_CACHE_DIR`), so
        // the file on disk can have gained entries — and other kernels'
        // sections — since this run loaded it. Union this kernel's in rather
        // than letting the last writer drop the others' verdicts, and carry
        // every other kernel's section through verbatim. A file that does not
        // parse is simply not merged, exactly as `load` would not have
        // trusted it; a damaged section is dropped.
        let on_disk = std::fs::read_to_string(Store::path(&self.dir)).ok();
        let journal = read_journal(&self.dir);
        let sections = on_disk.as_deref().and_then(|text| parse(text).ok()).unwrap_or_default();
        let journal_sections: Vec<Section> =
            journal.iter().filter_map(|(_, text)| parse(text).ok()).flatten().collect();
        let mut mine = self.entries.clone();
        // Every other kernel: carried through verbatim when it only appears in
        // one checksum-verified section (avoiding parsing/re-hashing millions
        // of lines during compaction), or merged by key when journal sections
        // also contribute entries for that kernel.
        enum OtherLines<'a> {
            Verbatim { sum: &'a str, body: &'a str },
            Merged(BTreeMap<&'a str, &'a str>),
        }
        let mut others: BTreeMap<&str, (u64, OtherLines<'_>)> = BTreeMap::new();
        for s in sections.iter().chain(journal_sections.iter()) {
            if s.kernel == kernel_semantics {
                let Ok(theirs) = s.entries() else { continue };
                for (k, e) in theirs {
                    mine.entry(k).or_insert(e);
                }
            } else {
                if !s.checksum_matches() {
                    continue;
                }
                // A legacy section has no stamp: it is aged from now.
                let used = s.used.unwrap_or(now);
                match others.entry(s.kernel) {
                    std::collections::btree_map::Entry::Vacant(v) if s.is_verbatim_body() => {
                        v.insert((used, OtherLines::Verbatim { sum: s.sum, body: s.body }));
                    }
                    std::collections::btree_map::Entry::Vacant(v) => {
                        let mut map = BTreeMap::new();
                        for line in s.body.lines() {
                            let key = line.split('\t').nth(1).unwrap_or("");
                            map.entry(key).or_insert(line);
                        }
                        v.insert((used, OtherLines::Merged(map)));
                    }
                    std::collections::btree_map::Entry::Occupied(mut o) => {
                        let slot = o.get_mut();
                        slot.0 = slot.0.max(used);
                        if let OtherLines::Verbatim { body: prev_body, .. } = slot.1 {
                            let mut map = BTreeMap::new();
                            for line in prev_body.lines() {
                                let key = line.split('\t').nth(1).unwrap_or("");
                                map.entry(key).or_insert(line);
                            }
                            slot.1 = OtherLines::Merged(map);
                        }
                        if let OtherLines::Merged(map) = &mut slot.1 {
                            for line in s.body.lines() {
                                let key = line.split('\t').nth(1).unwrap_or("");
                                map.entry(key).or_insert(line);
                            }
                        }
                    }
                }
            }
        }
        let mut others: Vec<(u64, &str, OtherLines<'_>)> = others
            .into_iter()
            .filter(|(_, (used, _))| now.saturating_sub(*used) < MAX_AGE_SECS)
            .map(|(k, (used, lines))| (used, k, lines))
            .collect();
        // Most recently used first, ties by fingerprint, so the file is a
        // deterministic function of what it holds.
        others.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(b.1)));
        others.truncate(MAX_KERNELS - 1);

        let body = body(&mine);
        let sum = hex(&crate::sha256::sha256(body.as_bytes()));
        let est_bytes = 256 + body.len() + others.iter().map(|(_, _, l)| match l {
            OtherLines::Verbatim { body, .. } => 160 + body.len(),
            OtherLines::Merged(m) => 160 + m.len() * 150,
        }).sum::<usize>();
        let mut out = String::with_capacity(est_bytes);
        use std::fmt::Write as _;
        let _ = writeln!(out, "heather-cache\t{FORMAT}");
        let _ = writeln!(out, "kernel\t{kernel_semantics}\t{now}\t{sum}");
        out.push_str(&body);
        for (used, kernel, lines) in &others {
            match lines {
                OtherLines::Verbatim { sum, body } => {
                    let _ = writeln!(out, "kernel\t{kernel}\t{used}\t{sum}");
                    out.push_str(body);
                }
                OtherLines::Merged(lines) => {
                    let mut h = crate::sha256::Sha256::new();
                    for l in lines.values() {
                        h.update(l.as_bytes());
                        h.update(b"\n");
                    }
                    let _ = writeln!(out, "kernel\t{kernel}\t{used}\t{}", hex(&h.finish()));
                    for l in lines.values() {
                        out.push_str(l);
                        out.push('\n');
                    }
                }
            }
        }
        // Write beside and rename: a run interrupted mid-write must leave the
        // previous cache intact rather than a truncated one that the checksum
        // would (correctly, but pointlessly) reject on every later run.
        // The temporary name is per writer, so two concurrent saves never
        // interleave into one torn file; each rename is atomic.
        let tmp = self.dir.join(format!("{FILE}.{}.tmp", unique_name()));
        std::fs::write(&tmp, out)?;
        std::fs::rename(&tmp, Store::path(&self.dir))?;
        let _ = std::fs::remove_file(Store::index_path(&self.dir));
        // Only the journal files read above: one written meanwhile stays for
        // the next compaction.
        for (path, _) in &journal {
            let _ = std::fs::remove_file(path);
        }
        self.fresh.lock().unwrap_or_else(|e| e.into_inner()).clear();
        Ok(())
    }
}

/// A file name no other writer uses: process id and the clock's nanoseconds.
fn unique_name() -> String {
    let nonce = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    format!("{}-{nonce}", std::process::id())
}

/// Every journal file of `dir`, path and text, in name order. A file removed
/// between the listing and the read (a compaction) is skipped.
fn read_journal(dir: &Path) -> Vec<(PathBuf, String)> {
    let Ok(listing) = std::fs::read_dir(Store::journal(dir)) else { return Vec::new() };
    let mut paths: Vec<PathBuf> = listing
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "tsv"))
        .collect();
    paths.sort();
    paths.into_iter().filter_map(|p| std::fs::read_to_string(&p).ok().map(|t| (p, t))).collect()
}

fn body(entries: &BTreeMap<Hash, Entry>) -> String {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(entries.len() * 150);
    for (k, e) in entries {
        let _ = writeln!(s, "ok\t{}\t{}\t{}", hex(k), hex(&e.iface), e.name);
    }
    s
}

/// One kernel's section, as read: its entry lines are kept as a raw slice into
/// the backing text until someone asks for them, so a reader pays to verify
/// and parse only its own kernel's section.
struct Section<'a> {
    kernel: &'a str,
    /// `None` for a [`LEGACY_FORMAT`] file, which recorded no stamp.
    used: Option<u64>,
    sum: &'a str,
    body: &'a str,
}

impl<'a> Section<'a> {
    fn is_verbatim_body(&self) -> bool {
        !self.body.contains('\r') && (self.body.is_empty() || self.body.ends_with('\n'))
    }

    fn line_count(&self) -> usize {
        self.body.lines().count()
    }

    fn checksum_matches(&self) -> bool {
        if self.is_verbatim_body() {
            hex(&crate::sha256::sha256(self.body.as_bytes())) == self.sum
        } else {
            let mut h = crate::sha256::Sha256::new();
            for l in self.body.lines() {
                h.update(l.as_bytes());
                h.update(b"\n");
            }
            hex(&h.finish()) == self.sum
        }
    }

    /// The section's entries, or why it cannot be trusted.
    fn entries(&self) -> Result<BTreeMap<Hash, Entry>, Rejected> {
        let bad = |why: &str| Rejected::Malformed(why.to_string());
        if !self.checksum_matches() {
            return Err(bad("the cache file's checksum does not match its contents"));
        }
        let mut entries = BTreeMap::new();
        for line in self.body.lines() {
            let mut f = line.split('\t');
            let (Some(verdict), Some(key_hex), Some(iface_hex), Some(name)) =
                (f.next(), f.next(), f.next(), f.next())
            else {
                return Err(bad("the cache file has a malformed entry line"));
            };
            // A short line is corruption; a *long* one is a newer writer's
            // extra column and is read up to what this version understands
            // (§8).
            if verdict != "ok" {
                return Err(bad("the cache file has a malformed entry line"));
            }
            let iface =
                unhex(iface_hex).ok_or_else(|| bad("a cache entry's interface hash is not a hash"))?;
            let key = unhex(key_hex).ok_or_else(|| bad("a cache entry's key is not a hash"))?;
            entries.insert(key, Entry { iface, name: name.into() });
        }
        Ok(entries)
    }

    /// Validate this section identically to [`Self::entries`] but keep only
    /// its sorted, deduplicated verdict keys — zero per-entry `Box<str>`
    /// allocations.
    fn keys_only(&self) -> Result<Vec<Hash>, Rejected> {
        let bad = |why: &str| Rejected::Malformed(why.to_string());
        if !self.checksum_matches() {
            return Err(bad("the cache file's checksum does not match its contents"));
        }
        let mut keys = Vec::with_capacity(self.body.len() / 150);
        for line in self.body.lines() {
            let mut f = line.split('\t');
            let (Some(verdict), Some(key_hex), Some(iface_hex), Some(_name)) =
                (f.next(), f.next(), f.next(), f.next())
            else {
                return Err(bad("the cache file has a malformed entry line"));
            };
            if verdict != "ok" {
                return Err(bad("the cache file has a malformed entry line"));
            }
            if unhex(iface_hex).is_none() {
                return Err(bad("a cache entry's interface hash is not a hash"));
            }
            let key = unhex(key_hex).ok_or_else(|| bad("a cache entry's key is not a hash"))?;
            keys.push(key);
        }
        keys.sort_unstable();
        keys.dedup();
        Ok(keys)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    mtime_secs: u64,
    mtime_nanos: u32,
    ino: u64,
}

impl FileStamp {
    fn of(meta: &std::fs::Metadata) -> Self {
        let (mtime_secs, mtime_nanos) = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map_or((0, 0), |d| (d.as_secs(), d.subsec_nanos()));
        #[cfg(unix)]
        let ino = {
            use std::os::unix::fs::MetadataExt as _;
            meta.ino()
        };
        #[cfg(not(unix))]
        let ino = 0;
        FileStamp { len: meta.len(), mtime_secs, mtime_nanos, ino }
    }
}

const INDEX_FIXED_HEADER: usize = 8 + 8 + 8 + 4 + 8 + 1 + 4 + 8;
const INDEX_SECTION_RECORD: usize = 32 + 1 + 1 + 8 + 8 + 8 + 32;

fn load_from_index(
    dir: &Path,
    base_meta: &std::fs::Metadata,
    kernel_semantics: &str,
) -> Option<Result<Store, (Store, Rejected)>> {
    use std::io::{Read as _, Seek as _, SeekFrom};
    let want_kernel = unhex(kernel_semantics)?;
    let want_stamp = FileStamp::of(base_meta);
    let mut file = std::fs::File::open(Store::index_path(dir)).ok()?;
    let mut fixed = [0u8; INDEX_FIXED_HEADER];
    file.read_exact(&mut fixed).ok()?;
    if &fixed[0..8] != INDEX_MAGIC {
        return None;
    }
    let stamp = FileStamp {
        len: u64::from_le_bytes(fixed[8..16].try_into().unwrap()),
        mtime_secs: u64::from_le_bytes(fixed[16..24].try_into().unwrap()),
        mtime_nanos: u32::from_le_bytes(fixed[24..28].try_into().unwrap()),
        ino: u64::from_le_bytes(fixed[28..36].try_into().unwrap()),
    };
    if stamp != want_stamp {
        return None;
    }
    let needs_prune = fixed[36] != 0;
    let section_count = u32::from_le_bytes(fixed[37..41].try_into().unwrap()) as usize;
    let total_entries = u64::from_le_bytes(fixed[41..49].try_into().unwrap()) as usize;
    if section_count > 1024 {
        return None;
    }
    let dir_bytes_len = section_count.checked_mul(INDEX_SECTION_RECORD)?;
    let mut rest = vec![0u8; dir_bytes_len + 32];
    file.read_exact(&mut rest).ok()?;
    let mut h = crate::sha256::Sha256::new();
    h.update(&fixed);
    h.update(&rest[..dir_bytes_len]);
    if h.finish() != rest[dir_bytes_len..] {
        return None;
    }
    let mut found = None;
    for i in 0..section_count {
        let rec = &rest[i * INDEX_SECTION_RECORD..(i + 1) * INDEX_SECTION_RECORD];
        let mut kh = [0u8; 32];
        kh.copy_from_slice(&rec[0..32]);
        if kh == want_kernel {
            let valid = rec[32] != 0;
            if !valid {
                // Fall back to entries-v1.tsv to report the exact Malformed error.
                return None;
            }
            let has_used = rec[33] != 0;
            let used = has_used.then(|| u64::from_le_bytes(rec[34..42].try_into().unwrap()));
            let count = u64::from_le_bytes(rec[42..50].try_into().unwrap()) as usize;
            let offset = u64::from_le_bytes(rec[50..58].try_into().unwrap());
            let mut sum = [0u8; 32];
            sum.copy_from_slice(&rec[58..90]);
            found = Some((used, count, offset, sum));
            break;
        }
    }
    let Some((used, count, offset, sum)) = found else {
        let mut empty = Store::empty(dir.to_path_buf());
        empty.needs_prune = needs_prune;
        return Some(Err((empty, Rejected::KernelChanged { entries: total_entries, kernels: section_count })));
    };
    let byte_len = count.checked_mul(32)?;
    file.seek(SeekFrom::Start(offset)).ok()?;
    let mut raw = vec![0u8; byte_len];
    file.read_exact(&mut raw).ok()?;
    if crate::sha256::sha256(&raw) != sum {
        return None;
    }
    let mut base_keys = Vec::with_capacity(count);
    for chunk in raw.chunks_exact(32) {
        let mut k = [0u8; 32];
        k.copy_from_slice(chunk);
        base_keys.push(k);
    }
    Some(Ok(Store {
        dir: dir.to_path_buf(),
        entries: BTreeMap::new(),
        base_keys,
        readonly_keys: Vec::new(),
        dirty: false,
        used,
        needs_prune,
        fresh: Default::default(),
    }))
}

fn build_index_and_load(
    dir: PathBuf,
    base_meta: &std::fs::Metadata,
    sections: &[Section<'_>],
    kernel_semantics: &str,
    needs_prune: bool,
) -> Result<Store, (Store, Rejected)> {
    let stamp = FileStamp::of(base_meta);
    let mut parsed_sections: Vec<(Hash, Option<u64>, Result<Vec<Hash>, Rejected>, usize)> =
        Vec::with_capacity(sections.len());
    let mut total_entries = 0usize;
    let mut mine_idx = None;
    for (idx, s) in sections.iter().enumerate() {
        let is_mine = s.kernel == kernel_semantics;
        if is_mine {
            mine_idx = Some(idx);
        }
        let kh = unhex(s.kernel).unwrap_or([0u8; 32]);
        let keys_res = s.keys_only();
        let count = match &keys_res {
            Ok(ks) => ks.len(),
            Err(_) => s.line_count(),
        };
        total_entries += count;
        parsed_sections.push((kh, s.used, keys_res, count));
    }

    // Best-effort atomic write of the verified binary index beside entries-v1.tsv.
    let header_len = INDEX_FIXED_HEADER + parsed_sections.len() * INDEX_SECTION_RECORD + 32;
    let data_bytes: usize = parsed_sections
        .iter()
        .map(|(_, _, r, _)| r.as_ref().map_or(0, |ks| ks.len() * 32))
        .sum();
    let mut out = Vec::with_capacity(header_len + data_bytes);
    out.extend_from_slice(INDEX_MAGIC);
    out.extend_from_slice(&stamp.len.to_le_bytes());
    out.extend_from_slice(&stamp.mtime_secs.to_le_bytes());
    out.extend_from_slice(&stamp.mtime_nanos.to_le_bytes());
    out.extend_from_slice(&stamp.ino.to_le_bytes());
    out.push(u8::from(needs_prune));
    out.extend_from_slice(&(parsed_sections.len() as u32).to_le_bytes());
    out.extend_from_slice(&(total_entries as u64).to_le_bytes());
    let mut offset = header_len as u64;
    let mut section_payloads: Vec<Vec<u8>> = Vec::with_capacity(parsed_sections.len());
    for (kh, used, keys_res, _) in &parsed_sections {
        out.extend_from_slice(kh);
        match keys_res {
            Ok(ks) => {
                let mut raw = Vec::with_capacity(ks.len() * 32);
                for k in ks {
                    raw.extend_from_slice(k);
                }
                let sum = crate::sha256::sha256(&raw);
                out.push(1);
                out.push(u8::from(used.is_some()));
                out.extend_from_slice(&used.unwrap_or(0).to_le_bytes());
                out.extend_from_slice(&(ks.len() as u64).to_le_bytes());
                out.extend_from_slice(&offset.to_le_bytes());
                out.extend_from_slice(&sum);
                offset += raw.len() as u64;
                section_payloads.push(raw);
            }
            Err(_) => {
                out.push(0);
                out.push(u8::from(used.is_some()));
                out.extend_from_slice(&used.unwrap_or(0).to_le_bytes());
                out.extend_from_slice(&0u64.to_le_bytes());
                out.extend_from_slice(&offset.to_le_bytes());
                out.extend_from_slice(&[0u8; 32]);
            }
        }
    }
    let header_sum = crate::sha256::sha256(&out);
    out.extend_from_slice(&header_sum);
    for raw in section_payloads {
        out.extend_from_slice(&raw);
    }
    let tmp = dir.join(format!("{INDEX_FILE}.{}.tmp", unique_name()));
    if std::fs::write(&tmp, &out).is_ok() {
        let _ = std::fs::rename(&tmp, Store::index_path(&dir));
    }

    let Some(idx) = mine_idx else {
        let mut empty = Store::empty(dir);
        empty.needs_prune = needs_prune;
        return Err((empty, Rejected::KernelChanged { entries: total_entries, kernels: sections.len() }));
    };
    let (_, used, keys_res, _) = parsed_sections.swap_remove(idx);
    match keys_res {
        Ok(base_keys) => Ok(Store {
            dir,
            entries: BTreeMap::new(),
            base_keys,
            readonly_keys: Vec::new(),
            dirty: false,
            used,
            needs_prune,
            fresh: Default::default(),
        }),
        Err(r) => Err((Store::empty(dir), r)),
    }
}

/// Split off the first line of `s` (stripping a trailing `\r` if present) and
/// return `(line, rest_after_newline)`.
fn take_line(s: &str) -> Option<(&str, &str)> {
    if s.is_empty() {
        return None;
    }
    match s.find('\n') {
        Some(pos) => Some((s[..pos].strip_suffix('\r').unwrap_or(&s[..pos]), &s[pos + 1..])),
        None => Some((s.strip_suffix('\r').unwrap_or(s), "")),
    }
}

/// The file's shape: a version header, then sections. Checksums and entry
/// fields are checked per section ([`Section::entries`]), so that a stale
/// kernel is reported as a stale kernel rather than as corruption, and so
/// that one kernel's damaged section is not every kernel's.
fn parse(text: &str) -> Result<Vec<Section<'_>>, Rejected> {
    let bad = |why: &str| Rejected::Malformed(why.to_string());

    let (header, rest) = take_line(text).ok_or_else(|| bad("the cache file is empty"))?;
    let version = header
        .strip_prefix("heather-cache\t")
        .ok_or_else(|| bad("the cache file does not start with a `heather-cache` header"))?;
    if version == LEGACY_FORMAT {
        return parse_legacy(rest);
    }
    if version != FORMAT {
        return Err(Rejected::Malformed(format!(
            "the cache file is format {version}, this build writes {FORMAT}"
        )));
    }
    if rest.is_empty() {
        return Err(bad("the cache file has no `kernel` section"));
    }
    if !rest.starts_with("kernel\t") {
        return Err(bad("the cache file has an entry before any `kernel` line"));
    }

    let mut sections: Vec<Section> = Vec::new();
    let mut cursor = rest;
    while !cursor.is_empty() {
        let (line, after_header) = take_line(cursor).expect("non-empty cursor");
        let krest = line
            .strip_prefix("kernel\t")
            .ok_or_else(|| bad("the cache file has a malformed `kernel` line"))?;
        let mut f = krest.split('\t');
        let (Some(kernel), Some(used_str), Some(sum)) = (f.next(), f.next(), f.next()) else {
            return Err(bad("the cache file has a malformed `kernel` line"));
        };
        if unhex(kernel).is_none() || unhex(sum).is_none() {
            return Err(bad("the cache file has a malformed `kernel` line"));
        }
        let used = used_str
            .parse::<u64>()
            .map_err(|_| bad("a cache section's last-used stamp is not a number"))?;
        if sections.iter().any(|s| s.kernel == kernel) {
            return Err(bad("the cache file has two sections for one kernel"));
        }
        let (body, next) = if after_header.starts_with("kernel\t") {
            ("", after_header)
        } else if let Some(rel) = after_header.find("\nkernel\t") {
            (&after_header[..rel + 1], &after_header[rel + 1..])
        } else {
            (after_header, "")
        };
        sections.push(Section { kernel, used: Some(used), sum, body });
        cursor = next;
    }
    if sections.is_empty() {
        return Err(bad("the cache file has no `kernel` section"));
    }
    Ok(sections)
}

/// A [`LEGACY_FORMAT`] file: one kernel, as one unstamped section.
fn parse_legacy(rest: &str) -> Result<Vec<Section<'_>>, Rejected> {
    let bad = |why: &str| Rejected::Malformed(why.to_string());
    let (kline, rest) = take_line(rest).ok_or_else(|| bad("the cache file has no `kernel-semantics` line"))?;
    let kernel = kline
        .strip_prefix("kernel-semantics\t")
        .ok_or_else(|| bad("the cache file has no `kernel-semantics` line"))?;
    let (sline, body) = take_line(rest).ok_or_else(|| bad("the cache file has no `checksum` line"))?;
    let sum = sline
        .strip_prefix("checksum\t")
        .ok_or_else(|| bad("the cache file has no `checksum` line"))?;
    Ok(vec![Section { kernel, used: None, sum, body }])
}
