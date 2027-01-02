//! Two-tier packed segment store (`segments.idx` + immutable `seg-*.k1p` hot
//! packs + `proof-*.k1p` cold opaque-proof packs).
//!
//! Hot packs hold module headers, inlined registry deltas, signatures, nominal
//! blocks, and reducible definition bodies (`~8 MiB` target per pack). Cold
//! packs hold opaque theorem and `MODULE_OPAQUE` proof bodies (`~32 MiB` target
//! per pack) and are opened lazily only when replay or `Segment::body()`
//! requests an opaque proof. All reads use lock-free `pread` on Unix over a
//! small shared FD pool so holding thousands of `Segment`s uses ~20 FDs total
//! and zero per-segment `Mutex<File>` contention.
use super::{Hash, invalid, storage::publish};
use heather_k1::hash::{HashMap, HashSet};
use heather_k1_store as store;
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::{self, Result, Write},
    path::{Path, PathBuf},
    sync::{
        Arc, Mutex, RwLock,
        atomic::{AtomicU64, Ordering},
    },
    time::{SystemTime, UNIX_EPOCH},
};

pub(super) const IDX_FILE: &str = "segments.idx";
pub(super) const LOCK_FILE: &str = "segments.lock";
const IDX_MAGIC: &[u8; 4] = b"K1P1";
const IDX_HEADER: usize = 8;
const ENTRY_BYTES: usize = 84;
const MAX_IDX_BYTES: u64 = 128 * 1024 * 1024;
const MAX_SLICE_BYTES: u64 = 512 << 20;
const HOT_PACK_MAX: u64 = 8 << 20;
const COLD_PACK_MAX: u64 = 32 << 20;

static NEXT_PACK_SEQ: AtomicU64 = AtomicU64::new(1);

fn fresh_pack_id() -> u64 {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos() as u64)
        .unwrap_or(0);
    let seq = NEXT_PACK_SEQ.fetch_add(1, Ordering::Relaxed);
    let pid = u64::from(std::process::id());
    let mut x = nanos ^ pid.rotate_left(21) ^ seq.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^= x >> 31;
    if x == 0 { 1 } else { x }
}

pub(super) fn hot_pack_path(dir: &Path, id: u64) -> PathBuf {
    dir.join(format!("seg-{id:016x}.k1p"))
}

pub(super) fn cold_pack_path(dir: &Path, id: u64) -> PathBuf {
    dir.join(format!("proof-{id:016x}.k1p"))
}

pub(super) fn parse_pack_filename(name: &str) -> Option<(bool, u64)> {
    let (is_hot, hex) = if let Some(rest) = name.strip_prefix("seg-").and_then(|s| s.strip_suffix(".k1p")) {
        (true, rest)
    } else {
        (false, name.strip_prefix("proof-").and_then(|s| s.strip_suffix(".k1p"))?)
    };
    if hex.len() != 16 || !hex.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f')) {
        return None;
    }
    let id = u64::from_str_radix(hex, 16).ok()?;
    (id != 0).then_some((is_hot, id))
}

/// An immutable pack file opened read-only for lock-free `pread` access.
#[derive(Debug)]
pub(super) struct PackFile {
    pub(super) path: PathBuf,
    #[cfg(unix)]
    file: File,
    #[cfg(not(unix))]
    file: Mutex<File>,
}

impl PackFile {
    fn from_file(path: PathBuf, file: File) -> Self {
        Self {
            path,
            #[cfg(unix)]
            file,
            #[cfg(not(unix))]
            file: Mutex::new(file),
        }
    }

    pub(super) fn read_exact_at(&self, offset: u64, len: u32) -> Result<Vec<u8>> {
        if u64::from(len) > MAX_SLICE_BYTES {
            return Err(invalid("segment size"));
        }
        let mut buf = Vec::new();
        buf.try_reserve_exact(len as usize).map_err(|_| io::ErrorKind::OutOfMemory)?;
        buf.resize(len as usize, 0);
        #[cfg(unix)]
        {
            use std::os::unix::fs::FileExt;
            self.file.read_exact_at(&mut buf, offset)?;
        }
        #[cfg(not(unix))]
        {
            use std::io::{Read, Seek, SeekFrom};
            let mut f = self.file.lock().map_err(|_| invalid("pack file lock"))?;
            f.seek(SeekFrom::Start(offset))?;
            f.read_exact(&mut buf)?;
        }
        Ok(buf)
    }

    pub(super) fn read_checked(&self, offset: u64, len: u32, expected_sum: u64) -> Result<Vec<u8>> {
        let buf = self.read_exact_at(offset, len)?;
        if store::checksum(&buf) != expected_sum {
            return Err(invalid("pack checksum"));
        }
        Ok(buf)
    }
}

/// One indexed segment entry in `segments.idx`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct PackEntry {
    pub(super) key: Hash,
    pub(super) hot_pack: u64,
    pub(super) hot_off: u64,
    pub(super) hot_len: u32,
    pub(super) hot_sum: u64,
    pub(super) cold_pack: u64,
    pub(super) cold_off: u64,
    pub(super) cold_len: u32,
}

impl PackEntry {
    fn encode(&self, slot: u8, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.key);
        out.push(slot);
        out.extend_from_slice(&[0; 3]);
        out.extend_from_slice(&self.hot_pack.to_le_bytes());
        out.extend_from_slice(&self.hot_off.to_le_bytes());
        out.extend_from_slice(&self.hot_len.to_le_bytes());
        out.extend_from_slice(&self.hot_sum.to_le_bytes());
        out.extend_from_slice(&self.cold_pack.to_le_bytes());
        out.extend_from_slice(&self.cold_off.to_le_bytes());
        out.extend_from_slice(&self.cold_len.to_le_bytes());
    }

    fn decode(raw: &[u8]) -> Option<(u8, Self)> {
        if raw.len() != ENTRY_BYTES { return None }
        let key: Hash = raw[0..32].try_into().ok()?;
        let slot = raw[32];
        let hot_pack = u64::from_le_bytes(raw[36..44].try_into().ok()?);
        let hot_off = u64::from_le_bytes(raw[44..52].try_into().ok()?);
        let hot_len = u32::from_le_bytes(raw[52..56].try_into().ok()?);
        let hot_sum = u64::from_le_bytes(raw[56..64].try_into().ok()?);
        let cold_pack = u64::from_le_bytes(raw[64..72].try_into().ok()?);
        let cold_off = u64::from_le_bytes(raw[72..80].try_into().ok()?);
        let cold_len = u32::from_le_bytes(raw[80..84].try_into().ok()?);
        Some((slot, Self { key, hot_pack, hot_off, hot_len, hot_sum, cold_pack, cold_off, cold_len }))
    }
}

#[derive(Debug)]
struct ActivePack {
    id: u64,
    write_file: File,
    read_file: Option<Arc<PackFile>>,
    pos: u64,
}

#[derive(Debug, Default)]
struct PackWriter {
    hot: Option<ActivePack>,
    cold: Option<ActivePack>,
    staged: Vec<(PackEntry, bool)>,
}

#[derive(Debug, Default)]
struct ValidatedIdx {
    bytes: Box<[u8]>,
    count: usize,
}

/// Shared handle to a cache directory's `segments/` pack store.
#[derive(Debug)]
pub(super) struct PackStore {
    dir: PathBuf,
    idx: RwLock<ValidatedIdx>,
    hot_files: RwLock<HashMap<u64, Arc<PackFile>>>,
    cold_files: RwLock<HashMap<u64, Arc<PackFile>>>,
    cold_lens: RwLock<HashMap<u64, u64>>,
    writer: Mutex<PackWriter>,
}

impl PackStore {
    pub(super) fn open(dir: &Path) -> Arc<Self> {
        let idx = read_valid_idx(&dir.join(IDX_FILE)).unwrap_or_default();
        Arc::new(Self {
            dir: dir.to_path_buf(),
            idx: RwLock::new(idx),
            hot_files: RwLock::new(HashMap::default()),
            cold_files: RwLock::new(HashMap::default()),
            cold_lens: RwLock::new(HashMap::default()),
            writer: Mutex::new(PackWriter::default()),
        })
    }

    pub(super) fn dir(&self) -> &Path { &self.dir }

    /// Look up `(key, slot)` (`slot = 0` current, `1` previous rollback copy) in `segments.idx`.
    pub(super) fn lookup(&self, key: Hash, slot: u8) -> Option<PackEntry> {
        let idx = self.idx.read().ok()?;
        lookup_in_idx(&idx, key, slot)
    }

    /// Verify that cold pack `pack_id` exists as a regular file with at least `end`
    /// bytes without reading or opening any proof payloads. Cached per pack file.
    pub(super) fn check_cold_bounds(&self, pack_id: u64, end: u64) -> Result<()> {
        if pack_id == 0 { return Err(invalid("missing cold pack")) }
        if let Ok(guard) = self.cold_lens.read()
            && let Some(&len) = guard.get(&pack_id)
        {
            return if end <= len { Ok(()) } else { Err(invalid("truncated cold pack")) };
        }
        let path = cold_pack_path(&self.dir, pack_id);
        let meta = fs::symlink_metadata(&path)?;
        if !meta.is_file() { return Err(invalid("non-regular pack")) }
        let len = meta.len();
        if let Ok(mut guard) = self.cold_lens.write() {
            guard.insert(pack_id, len);
        }
        if end <= len { Ok(()) } else { Err(invalid("truncated cold pack")) }
    }

    pub(super) fn open_hot(&self, pack_id: u64) -> Result<Arc<PackFile>> {
        if pack_id == 0 { return Err(invalid("missing hot pack")) }
        if let Ok(guard) = self.hot_files.read()
            && let Some(f) = guard.get(&pack_id)
        {
            return Ok(Arc::clone(f));
        }
        let path = hot_pack_path(&self.dir, pack_id);
        let meta = fs::symlink_metadata(&path)?;
        if !meta.is_file() { return Err(invalid("non-regular pack")) }
        let file = File::open(&path)?;
        let pf = Arc::new(PackFile::from_file(path, file));
        if let Ok(mut guard) = self.hot_files.write() {
            guard.insert(pack_id, Arc::clone(&pf));
        }
        Ok(pf)
    }

    pub(super) fn open_cold(&self, pack_id: u64) -> Result<Arc<PackFile>> {
        if pack_id == 0 { return Err(invalid("missing cold pack")) }
        if let Ok(guard) = self.cold_files.read()
            && let Some(f) = guard.get(&pack_id)
        {
            return Ok(Arc::clone(f));
        }
        let path = cold_pack_path(&self.dir, pack_id);
        let meta = fs::symlink_metadata(&path)?;
        if !meta.is_file() { return Err(invalid("non-regular pack")) }
        let file = File::open(&path)?;
        let pf = Arc::new(PackFile::from_file(path, file));
        if let Ok(mut guard) = self.cold_files.write() {
            guard.insert(pack_id, Arc::clone(&pf));
        }
        Ok(pf)
    }

    pub(super) fn read_hot(&self, entry: &PackEntry) -> Result<(Arc<PackFile>, Vec<u8>)> {
        let pf = self.open_hot(entry.hot_pack)?;
        let bytes = pf.read_checked(entry.hot_off, entry.hot_len, entry.hot_sum)?;
        Ok((pf, bytes))
    }

    /// Append a newly built segment's `(hot, cold)` bytes to the active pack files.
    /// Returns immediately readable pack coordinates and hot `PackFile` handle;
    /// call [`Self::flush_index`] to publish staged entries into `segments.idx`.
    pub(super) fn append(&self, key: Hash, hot: &[u8], cold: &[u8]) -> Result<(PackEntry, Arc<PackFile>)> {
        self.append_inner(key, hot, cold, true)
    }

    fn append_inner(&self, key: Hash, hot: &[u8], cold: &[u8], keep_older: bool) -> Result<(PackEntry, Arc<PackFile>)> {
        let hot_len = u32::try_from(hot.len()).map_err(|_| invalid("segment size"))?;
        let cold_len = u32::try_from(cold.len()).map_err(|_| invalid("segment size"))?;
        let hot_sum = store::checksum(hot);

        let mut writer = self.writer.lock().map_err(|_| invalid("pack writer lock"))?;
        if writer.hot.as_ref().is_some_and(|p| p.pos > 0 && p.pos.saturating_add(u64::from(hot_len)) > HOT_PACK_MAX) {
            writer.hot = None;
        }
        if writer.hot.is_none() {
            let active = create_pack(&self.dir, true)?;
            if let Ok(mut guard) = self.hot_files.write() {
                guard.insert(active.id, Arc::clone(active.read_file.as_ref().unwrap()));
            }
            writer.hot = Some(active);
        }
        let hot_active = writer.hot.as_mut().unwrap();
        let hot_pack = hot_active.id;
        let hot_off = hot_active.pos;
        hot_active.write_file.write_all(hot)?;
        hot_active.pos = hot_off + u64::from(hot_len);
        let hot_file = Arc::clone(hot_active.read_file.as_ref().unwrap());

        let (cold_pack, cold_off) = if cold_len == 0 {
            (0u64, 0u64)
        } else {
            if writer.cold.as_ref().is_some_and(|p| p.pos > 0 && p.pos.saturating_add(u64::from(cold_len)) > COLD_PACK_MAX) {
                writer.cold = None;
            }
            if writer.cold.is_none() {
                writer.cold = Some(create_pack(&self.dir, false)?);
            }
            let cold_active = writer.cold.as_mut().unwrap();
            let id = cold_active.id;
            let off = cold_active.pos;
            cold_active.write_file.write_all(cold)?;
            cold_active.pos = off + u64::from(cold_len);
            (id, off)
        };

        let entry = PackEntry { key, hot_pack, hot_off, hot_len, hot_sum, cold_pack, cold_off, cold_len };
        writer.staged.push((entry, keep_older));
        Ok((entry, hot_file))
    }

    /// Merge all staged segment entries into `segments.idx` atomically under `segments.lock`.
    pub(super) fn flush_index(&self) -> Result<()> {
        let staged = {
            let mut writer = self.writer.lock().map_err(|_| invalid("pack writer lock"))?;
            // Close active write handles once a build batch finishes to keep FD usage minimal.
            writer.hot = None;
            writer.cold = None;
            std::mem::take(&mut writer.staged)
        };
        if staged.is_empty() { return Ok(()) }
        fs::create_dir_all(&self.dir)?;
        let lock_path = self.dir.join(LOCK_FILE);
        let lock = File::options().create(true).truncate(false).write(true).open(&lock_path)?;
        let _ = lock.lock();

        let idx_path = self.dir.join(IDX_FILE);
        let mut map = BTreeMap::new();
        if let Some(existing) = read_valid_idx(&idx_path) {
            decode_all_idx(&existing, &mut map);
        }
        for (entry, keep_older) in staged {
            if keep_older
                && let Some(&prev) = map.get(&(entry.key, 0))
                && (prev.hot_len != entry.hot_len || prev.hot_sum != entry.hot_sum || prev.cold_len != entry.cold_len)
            {
                map.insert((entry.key, 1), prev);
            }
            map.insert((entry.key, 0), entry);
        }
        let idx_bytes = encode_idx(&map)?;
        publish(&idx_path, &idx_bytes)?;
        if let Ok(mut guard) = self.idx.write() {
            *guard = ValidatedIdx { bytes: idx_bytes.into_boxed_slice(), count: map.len() };
        }
        drop(lock);
        Ok(())
    }

    /// Replace `(key, 0)` directly (and drop any `(key, 1)` fallback) with `hot`/`cold` bytes.
    /// Used by cache tampering tests to install forged or edited K1DB segments.
    pub(super) fn overwrite_key(&self, key: Hash, hot: &[u8], cold: &[u8]) -> Result<()> {
        let (entry, _) = self.append_inner(key, hot, cold, false)?;
        // Drain writer immediately and install directly, clearing any `slot = 1` fallback.
        {
            let mut writer = self.writer.lock().map_err(|_| invalid("pack writer lock"))?;
            writer.hot = None;
            writer.cold = None;
            writer.staged.clear();
        }
        fs::create_dir_all(&self.dir)?;
        let lock_path = self.dir.join(LOCK_FILE);
        let lock = File::options().create(true).truncate(false).write(true).open(&lock_path)?;
        let _ = lock.lock();
        let idx_path = self.dir.join(IDX_FILE);
        let mut map = BTreeMap::new();
        if let Some(existing) = read_valid_idx(&idx_path) {
            decode_all_idx(&existing, &mut map);
        }
        map.remove(&(key, 1));
        map.insert((key, 0), entry);
        let idx_bytes = encode_idx(&map)?;
        publish(&idx_path, &idx_bytes)?;
        if let Ok(mut guard) = self.idx.write() {
            *guard = ValidatedIdx { bytes: idx_bytes.into_boxed_slice(), count: map.len() };
        }
        drop(lock);
        Ok(())
    }

    /// Remove `(key, 0)` and `(key, 1)` from `segments.idx` (used by tests simulating missing cache entries).
    pub(super) fn remove_key(&self, key: Hash) -> Result<()> {
        let lock_path = self.dir.join(LOCK_FILE);
        let lock = File::options().create(true).truncate(false).write(true).open(&lock_path)?;
        let _ = lock.lock();
        let idx_path = self.dir.join(IDX_FILE);
        let mut map = BTreeMap::new();
        if let Some(existing) = read_valid_idx(&idx_path) {
            decode_all_idx(&existing, &mut map);
        }
        map.remove(&(key, 0));
        map.remove(&(key, 1));
        let idx_bytes = encode_idx(&map)?;
        publish(&idx_path, &idx_bytes)?;
        if let Ok(mut guard) = self.idx.write() {
            *guard = ValidatedIdx { bytes: idx_bytes.into_boxed_slice(), count: map.len() };
        }
        drop(lock);
        Ok(())
    }
}

fn create_pack(dir: &Path, is_hot: bool) -> Result<ActivePack> {
    fs::create_dir_all(dir)?;
    for _ in 0..32 {
        let id = fresh_pack_id();
        let path = if is_hot { hot_pack_path(dir, id) } else { cold_pack_path(dir, id) };
        match File::options().read(true).write(true).create_new(true).open(&path) {
            Ok(write_file) => {
                let read_file = if is_hot {
                    let read_handle = File::open(&path)?;
                    Some(Arc::new(PackFile::from_file(path, read_handle)))
                } else {
                    None
                };
                return Ok(ActivePack {
                    id,
                    write_file,
                    read_file,
                    pos: 0,
                });
            }
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    }
    Err(invalid("cannot allocate pack file"))
}

fn read_valid_idx(path: &Path) -> Option<ValidatedIdx> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.len() > MAX_IDX_BYTES { return None }
    let bytes = fs::read(path).ok()?;
    let count = validate_idx(&bytes)?;
    Some(ValidatedIdx { bytes: bytes.into_boxed_slice(), count })
}

fn validate_idx(bytes: &[u8]) -> Option<usize> {
    if bytes.len() < IDX_HEADER + 8 { return None }
    let (body, sum_bytes) = bytes.split_last_chunk::<8>()?;
    if store::checksum(body) != u64::from_le_bytes(*sum_bytes) { return None }
    if &body[..4] != IDX_MAGIC { return None }
    let count = u32::from_le_bytes(body[4..8].try_into().ok()?) as usize;
    let expected = IDX_HEADER.checked_add(count.checked_mul(ENTRY_BYTES)?)?;
    (expected == body.len()).then_some(count)
}

fn lookup_in_idx(idx: &ValidatedIdx, key: Hash, slot: u8) -> Option<PackEntry> {
    let bytes = &idx.bytes;
    let mut lo = 0usize;
    let mut hi = idx.count;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let off = IDX_HEADER + mid * ENTRY_BYTES;
        let entry = &bytes[off..off + ENTRY_BYTES];
        match (&entry[0..32], entry[32]).cmp(&(&key[..], slot)) {
            std::cmp::Ordering::Less => lo = mid + 1,
            std::cmp::Ordering::Greater => hi = mid,
            std::cmp::Ordering::Equal => return PackEntry::decode(entry).map(|(_, e)| e),
        }
    }
    None
}

fn decode_all_idx(idx: &ValidatedIdx, out: &mut BTreeMap<(Hash, u8), PackEntry>) {
    let bytes = &idx.bytes;
    for i in 0..idx.count {
        let off = IDX_HEADER + i * ENTRY_BYTES;
        if let Some((slot, entry)) = PackEntry::decode(&bytes[off..off + ENTRY_BYTES]) {
            out.insert((entry.key, slot), entry);
        }
    }
}

fn encode_idx(entries: &BTreeMap<(Hash, u8), PackEntry>) -> Result<Vec<u8>> {
    let count = u32::try_from(entries.len()).map_err(|_| invalid("segment index overflow"))?;
    let mut out = Vec::with_capacity(IDX_HEADER + entries.len() * ENTRY_BYTES + 8);
    out.extend_from_slice(IDX_MAGIC);
    out.extend_from_slice(&count.to_le_bytes());
    for (&(_, slot), entry) in entries {
        entry.encode(slot, &mut out);
    }
    let sum = store::checksum(&out);
    out.extend_from_slice(&sum.to_le_bytes());
    Ok(out)
}

/// Collect live pack IDs referenced by `segments.idx`, returning an error if
/// `segments.idx` exists and is corrupt.
pub(super) fn live_packs(dir: &Path) -> Result<(HashSet<u64>, HashSet<u64>)> {
    let idx_path = dir.join(IDX_FILE);
    let mut live_hot = HashSet::default();
    let mut live_cold = HashSet::default();
    match fs::symlink_metadata(&idx_path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok((live_hot, live_cold)),
        Err(e) => return Err(e),
        Ok(meta) if !meta.is_file() => return Err(invalid("cache symlink")),
        Ok(_) => {}
    }
    let bytes = fs::read(&idx_path)?;
    let Some(count) = validate_idx(&bytes) else {
        return Err(invalid("corrupt segments index"));
    };
    let validated = ValidatedIdx { bytes: bytes.into_boxed_slice(), count };
    let mut map = BTreeMap::new();
    decode_all_idx(&validated, &mut map);
    for entry in map.values() {
        if entry.hot_pack != 0 { live_hot.insert(entry.hot_pack); }
        if entry.cold_pack != 0 { live_cold.insert(entry.cold_pack); }
    }
    Ok((live_hot, live_cold))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pack_store_round_trip_rollback_cold_bounds_and_live_packs() {
        let dir = std::env::temp_dir().join(format!("k1-pack-test-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let store = PackStore::open(&dir);
        let k1 = [1u8; 32];
        let k2 = [2u8; 32];
        let (e1, _) = store.append(k1, b"hot-one", b"cold-proof-one").unwrap();
        let (e2, _) = store.append(k2, b"hot-two", b"").unwrap();
        store.flush_index().unwrap();

        let reopened = PackStore::open(&dir);
        assert_eq!(reopened.lookup(k1, 0), Some(e1));
        assert_eq!(reopened.lookup(k1, 1), None);
        assert_eq!(reopened.lookup(k2, 0), Some(e2));
        assert_eq!(reopened.read_hot(&e1).unwrap().1, b"hot-one");
        reopened.check_cold_bounds(e1.cold_pack, e1.cold_off + u64::from(e1.cold_len)).unwrap();
        let cold_pf = reopened.open_cold(e1.cold_pack).unwrap();
        assert_eq!(cold_pf.read_exact_at(e1.cold_off, e1.cold_len).unwrap(), b"cold-proof-one");

        // Writing a different version of k1 promotes the previous entry into slot 1.
        let (e1_v2, _) = reopened.append(k1, b"hot-one-v2", b"cold-proof-v2").unwrap();
        reopened.flush_index().unwrap();
        assert_eq!(reopened.lookup(k1, 0), Some(e1_v2));
        assert_eq!(reopened.lookup(k1, 1), Some(e1));

        // live_packs tracks both current and slot-1 packs.
        let (live_hot, live_cold) = live_packs(&dir).unwrap();
        assert!(live_hot.contains(&e1.hot_pack) && live_hot.contains(&e1_v2.hot_pack));
        assert!(live_cold.contains(&e1.cold_pack) && live_cold.contains(&e1_v2.cold_pack));

        // overwrite_key replaces slot 0 and clears slot 1; remove_key removes both.
        reopened.overwrite_key(k1, b"overwritten", b"").unwrap();
        assert_eq!(reopened.lookup(k1, 1), None);
        assert_eq!(reopened.read_hot(&reopened.lookup(k1, 0).unwrap()).unwrap().1, b"overwritten");
        reopened.remove_key(k1).unwrap();
        assert_eq!(reopened.lookup(k1, 0), None);

        // Truncating a cold pack is caught immediately by check_cold_bounds on a fresh handle.
        fs::write(cold_pack_path(&dir, e1.cold_pack), b"short").unwrap();
        let fresh = PackStore::open(&dir);
        assert!(fresh.check_cold_bounds(e1.cold_pack, e1.cold_off + u64::from(e1.cold_len)).is_err());

        // Corrupt segments.idx causes live_packs to refuse pruning.
        fs::write(dir.join(IDX_FILE), b"corrupt").unwrap();
        assert!(live_packs(&dir).is_err());

        fs::remove_dir_all(&dir).unwrap();
    }
}
