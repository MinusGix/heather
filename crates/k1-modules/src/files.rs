//! Resolve one entry's reachable source snapshot in import order.
//! Module paths select files. Namespaces are declared in the files themselves.
use heather_k1::hash::{HashMap, HashSet};
use heather_k1_store as store;
use heather_syntax_v2::{self as syntax, Item, Span};
use std::{
    collections::BTreeMap,
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
    sync::{
        Arc, OnceLock, RwLock,
        atomic::{AtomicU64, Ordering},
    },
    time::{Duration, SystemTime, UNIX_EPOCH},
};

#[derive(Clone, Default)]
pub struct Source {
    pub path: PathBuf,
    pub text: String,
    pub name: String,
    pub imports: Vec<String>,
    /// Whether it is part of the library, and not of what is checked.
    pub library: bool,
    /// Whether this file was requested directly, so its `test theorem`s are checked.
    pub entry: bool,
    /// Imports that lead nowhere, and lines among them that can't be read. Only
    /// [discover_every] returns a file that has any.
    pub refused: Vec<(Span, String)>,
    /// Lazily memoized SHA-256 digest of `text` so callers never hash unchanged text twice.
    #[doc(hidden)]
    pub cached_hash: OnceLock<[u8; 32]>,
}

impl Source {
    #[inline]
    pub fn text_hash(&self) -> [u8; 32] {
        *self.cached_hash.get_or_init(|| super::digest(self.text.as_bytes()))
    }
}

struct Frame {
    file: Source,
    pending: std::vec::IntoIter<(PathBuf, Span)>,
}
impl Frame {
    fn paths(&self) -> Vec<PathBuf> { self.pending.as_slice().iter().map(|(path, _)| path.clone()).collect() }
}

/// The folders where imports start. A project has its own files and the
/// library. `a::b` is in the library if the project has no `a`.
#[derive(Clone, PartialEq)]
pub struct Roots {
    start: PathBuf,
    /// The folder with `std`, or what to tell someone who imports from it.
    library: Result<PathBuf, String>,
}

impl From<&Path> for Roots {
    fn from(start: &Path) -> Self { Self { start: start.to_owned(), library: Err(String::new()) } }
}
impl From<&PathBuf> for Roots {
    fn from(start: &PathBuf) -> Self { start.as_path().into() }
}

impl Roots {
    pub fn new(start: &Path, library: &Result<PathBuf, String>) -> Result<Self, String> {
        Self { start: start.to_owned(), library: library.clone() }.canonical()
    }

    fn canonical(&self) -> Result<Self, String> {
        let start = canonical(&self.start)?;
        if !start.is_dir() {
            return Err(format!("{}: expected a directory", start.display()));
        }
        let library = self.library.as_deref().map_err(String::clone).and_then(canonical);
        Ok(Self { start, library })
    }

    /// The folder that a file belongs to. One may contain the other.
    fn of(&self, path: &Path) -> &Path {
        match &self.library {
            Ok(library) if path.starts_with(library)
                && !(path.starts_with(&self.start) && self.start.starts_with(library)) => library,
            _ => &self.start,
        }
    }

    /// Whether this file is part of the library and not of what is checked.
    pub fn in_library(&self, path: &Path) -> bool { self.of(path) != self.start }

    /// The primary source root folder.
    pub fn start(&self) -> &Path { &self.start }

    /// The standard library root folder, if configured.
    pub fn library(&self) -> Option<&Path> { self.library.as_deref().ok() }

    /// Canonical module name for a file under these roots.
    pub fn module_name(&self, path: &Path) -> String { module_name(self, path) }

    /// Resolve an import path (`import a::b;` or `self::x` / `super::y`) from `from`.
    pub fn resolve_import_path(&self, from: &Path, names: &[&str]) -> Result<PathBuf, String> {
        resolve_import(self, from, names)
    }

    /// The folder that has the module path `names`, for an import in `from`.
    fn holding(&self, from: &Path, names: &[&str]) -> &Path {
        let own = self.of(from);
        match &self.library {
            // A library file can only import from the library. Looking up
            // each first component on disk would choose the same folder.
            Ok(library) if own != library && !has(own, names[0]) && has(library, names[0]) => library,
            _ => own,
        }
    }

    /// The file of a module, if there is one.
    pub fn locate(&self, module: &[&str]) -> Option<PathBuf> {
        Some(file(self.holding(&self.start, module), module)).filter(|path| path.is_file())
    }

    /// Why there is no module of this name, as further lines of a message.
    pub fn no_module(&self, module: &[&str]) -> String {
        self.advice(&self.start, module, &file(self.holding(&self.start, module), module))
    }

    /// What to write instead of an import that names no file.
    fn advice(&self, from: &Path, names: &[&str], looked: &Path) -> String {
        let library = self.library.as_deref().ok();
        let written = |path: &[&str]| path.join("::");
        let last = names[names.len() - 1];
        if !matches!(names[0], "self" | "super") {
            if from.parent().is_some_and(|dir| dir != self.of(from) && file(dir, names).is_file()) {
                return format!("\nFor the file beside this one, write `import self::{};`", written(names))
            }
            if names.len() == 1 && library.is_some_and(|dir| file(&dir.join("std"), names).is_file()) {
                return format!("\nDid you mean `std::{last}`?")
            }
        }
        let mut found = beside(looked);
        if names.len() == 1 && let Some(library) = library { found.extend(beside(&file(library, names))) }
        if let Some(near) = nearest(last, found.iter().map(String::as_str)) {
            let mut names = names.to_vec();
            *names.last_mut().unwrap() = near;
            return format!("\nDid you mean `{}`?", written(&names))
        }
        // `import std::num::gcd;`, where `gcd` is in the module `std::num`.
        if let [module @ .., name] = names && !module.is_empty() && looked.parent().is_some_and(|dir| dir.with_extension("hthr").is_file()) {
            let module = written(module);
            return format!("\n`{module}` is a module. To choose a name from it, write `import {module}::{{{name}}};`")
        }
        String::new()
    }
}

fn file(root: &Path, module: &[&str]) -> PathBuf {
    let mut path = root.to_owned();
    path.extend(module);
    path.set_extension("hthr");
    path
}

fn has(root: &Path, name: &str) -> bool { root.join(name).is_dir() || file(root, &[name]).is_file() }

/// The modules and folders in the same place as this file.
fn beside(path: &Path) -> Vec<String> {
    let entries = path.parent().and_then(|dir| fs::read_dir(dir).ok()).into_iter().flatten().flatten();
    entries.filter_map(|entry| {
        let name = entry.file_name().into_string().ok()?;
        match name.strip_suffix(".hthr") {
            Some(module) => Some(module.to_owned()),
            None => entry.path().is_dir().then_some(name),
        }
    }).collect()
}

/// The word that `written` was probably meant to be.
pub fn nearest<'a>(written: &str, known: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    // One letter too many, too few or wrong, or two that changed places.
    let distance = |a: &str, b: &str| {
        let (a, b): (Vec<_>, Vec<_>) = (a.chars().collect(), b.chars().collect());
        let mut rows = vec![(0..=b.len()).collect::<Vec<_>>()];
        for i in 0..a.len() {
            let mut row = vec![i + 1];
            for j in 0..b.len() {
                let mut best = (rows[i][j] + usize::from(a[i] != b[j])).min(row[j] + 1).min(rows[i][j + 1] + 1);
                if i > 0 && j > 0 && a[i] == b[j - 1] && a[i - 1] == b[j] { best = best.min(rows[i - 1][j - 1] + 1) }
                row.push(best)
            }
            rows.push(row)
        }
        rows[a.len()][b.len()]
    };
    let near = known.into_iter().map(|word| (distance(written, word), word)).min()?;
    (near.0 <= (written.chars().count() / 3).clamp(1, 3)).then_some(near.1)
}

fn module_name(roots: &Roots, path: &Path) -> String {
    path.strip_prefix(roots.of(path))
        .unwrap_or(path)
        .with_extension("")
        .to_string_lossy()
        .replace(std::path::MAIN_SEPARATOR, "::")
}

type CanonCache = std::sync::RwLock<HashMap<PathBuf, PathBuf>>;

fn canonical_cached(target: &Path, cache: Option<&CanonCache>) -> io::Result<PathBuf> {
    if let Some(cache) = cache
        && let Ok(guard) = cache.read()
        && let Some(hit) = guard.get(target)
    {
        return Ok(hit.clone());
    }
    let resolved = target.canonicalize()?;
    if let Some(cache) = cache
        && let Ok(mut guard) = cache.write()
    {
        guard.insert(target.to_path_buf(), resolved.clone());
    }
    Ok(resolved)
}

fn resolve_import(roots: &Roots, path: &Path, names: &[&str]) -> Result<PathBuf, String> {
    resolve_import_cached(roots, path, names, None)
}

fn resolve_import_cached(roots: &Roots, path: &Path, names: &[&str], cache: Option<&CanonCache>) -> Result<PathBuf, String> {
    let own = roots.of(path);
    let mut target = roots.holding(path, names).to_owned();
    let mut rest = names;
    if matches!(rest.first(), Some(&"self" | &"super")) {
        target = path.parent().unwrap().to_owned();
        if let ["self", tail @ ..] = rest {
            rest = tail;
        }
        while let ["super", tail @ ..] = rest {
            if target == own || !target.pop() {
                return Err(escapes(own));
            }
            rest = tail;
        }
    }
    if rest.is_empty() {
        return Err("expected module after relative prefix".into());
    }
    target.extend(rest);
    target.set_extension("hthr");
    let fail = |reason: String| format!("cannot import {} ({}): {reason}", names.join("::"), target.display());
    if names[0] == "std" && let Err(missing) = &roots.library && !missing.is_empty() && !target.is_file() {
        return Err(format!("cannot import {}: {missing}", names.join("::")));
    }
    let resolved = canonical_cached(&target, cache).map_err(|e| fail(match e.kind() {
        io::ErrorKind::NotFound => format!("there is no such file{}", roots.advice(path, names, &target)),
        _ => e.to_string(),
    }))?;
    if roots.of(&resolved) != roots.holding(path, names) || !resolved.starts_with(roots.of(&resolved)) {
        return Err(fail(escapes(own)));
    }
    Ok(resolved)
}

type RawImport = (Vec<String>, Span);

const MAX_DISK_CACHE_ENTRIES: usize = 8192;
const MAX_STAT_MANIFEST_ENTRIES: usize = 16384;
const MAX_STAT_MANIFEST_BYTES: u64 = 64 * 1024 * 1024;
const STAT_MANIFEST_FILE: &str = "files-stat-v1.bin";
const STAT_MANIFEST_MAGIC: &[u8; 8] = b"K1FS0001";
#[cfg(unix)]
const STAT_PLATFORM_TAG: u8 = 1;
#[cfg(not(unix))]
const STAT_PLATFORM_TAG: u8 = 2;

#[cfg(unix)]
fn unix_duration(sec: i64, nsec: i64) -> Option<Duration> {
    let s = u64::try_from(sec).ok()?;
    let ns = u32::try_from(nsec).ok().filter(|&n| n < 1_000_000_000)?;
    Some(Duration::new(s, ns))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FileStamp {
    len: u64,
    #[cfg(unix)]
    unix: (i64, i64, i64, i64, u64, u64),
    #[cfg(not(unix))]
    modified: Option<SystemTime>,
}

impl FileStamp {
    fn of(meta: &fs::Metadata) -> Self {
        #[cfg(unix)]
        {
            use std::os::unix::fs::MetadataExt;
            Self {
                len: meta.len(),
                unix: (meta.mtime(), meta.mtime_nsec(), meta.ctime(), meta.ctime_nsec(), meta.ino(), meta.dev()),
            }
        }
        #[cfg(not(unix))]
        {
            Self { len: meta.len(), modified: meta.modified().ok() }
        }
    }

    /// Racy-clean guard: a file's `mtime` (and `ctime` on Unix) must be strictly
    /// more than 2 seconds older than `now` before its metadata stamp can be
    /// trusted or cached without re-reading disk contents.
    fn is_racy_clean(&self, now: SystemTime) -> bool {
        #[cfg(unix)]
        {
            let (m_sec, m_nsec, c_sec, c_nsec, _, _) = self.unix;
            let (Some(m), Some(c), Ok(now_dur)) = (
                unix_duration(m_sec, m_nsec),
                unix_duration(c_sec, c_nsec),
                now.duration_since(UNIX_EPOCH),
            ) else {
                return false;
            };
            m.max(c).checked_add(Duration::from_secs(2)).is_some_and(|t| t < now_dur)
        }
        #[cfg(not(unix))]
        {
            self.modified
                .and_then(|m| m.checked_add(Duration::from_secs(2)))
                .is_some_and(|t| t < now)
        }
    }

    fn encode(&self, out: &mut Vec<u8>) -> bool {
        #[cfg(unix)]
        {
            out.extend_from_slice(&self.len.to_le_bytes());
            let (ms, mns, cs, cns, ino, dev) = self.unix;
            out.extend_from_slice(&ms.to_le_bytes());
            out.extend_from_slice(&mns.to_le_bytes());
            out.extend_from_slice(&cs.to_le_bytes());
            out.extend_from_slice(&cns.to_le_bytes());
            out.extend_from_slice(&ino.to_le_bytes());
            out.extend_from_slice(&dev.to_le_bytes());
            true
        }
        #[cfg(not(unix))]
        {
            let Some(dur) = self.modified.and_then(|m| m.duration_since(UNIX_EPOCH).ok()) else {
                return false;
            };
            out.extend_from_slice(&self.len.to_le_bytes());
            out.extend_from_slice(&dur.as_secs().to_le_bytes());
            out.extend_from_slice(&dur.subsec_nanos().to_le_bytes());
            true
        }
    }

    fn decode(data: &mut &[u8]) -> Option<Self> {
        let len = u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
        #[cfg(unix)]
        {
            let ms = i64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let mns = i64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let cs = i64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let cns = i64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let ino = u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let dev = u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            Some(Self { len, unix: (ms, mns, cs, cns, ino, dev) })
        }
        #[cfg(not(unix))]
        {
            let secs = u64::from_le_bytes(data.split_off(..8)?.try_into().ok()?);
            let nanos = u32::from_le_bytes(data.split_off(..4)?.try_into().ok()?);
            if nanos >= 1_000_000_000 { return None; }
            let modified = UNIX_EPOCH.checked_add(Duration::new(secs, nanos))?;
            Some(Self { len, modified: Some(modified) })
        }
    }
}

struct CachedDiskSource {
    stamp: FileStamp,
    text: String,
    hash: [u8; 32],
    raw_imports: Arc<[RawImport]>,
    parse_errors: Vec<(Span, String)>,
}

#[derive(Clone)]
struct StatManifestEntry {
    stamp: FileStamp,
    hash: [u8; 32],
    raw_imports: Arc<[RawImport]>,
}

#[derive(Default)]
struct StatCacheState {
    dir: Option<PathBuf>,
    loaded_for: Option<PathBuf>,
    entries: HashMap<PathBuf, StatManifestEntry>,
    evicted: HashSet<PathBuf>,
    dirty: bool,
}

enum CacheUpdate {
    None,
    FromManifest(PathBuf, Arc<CachedDiskSource>),
    FreshClean(PathBuf, Arc<CachedDiskSource>),
    Evict(PathBuf),
}

static DISK_FILE_CACHE: OnceLock<RwLock<HashMap<PathBuf, Arc<CachedDiskSource>>>> = OnceLock::new();
static STAT_CACHE: OnceLock<RwLock<StatCacheState>> = OnceLock::new();

fn disk_cache() -> &'static RwLock<HashMap<PathBuf, Arc<CachedDiskSource>>> {
    DISK_FILE_CACHE.get_or_init(|| RwLock::new(HashMap::default()))
}

fn stat_cache() -> &'static RwLock<StatCacheState> {
    STAT_CACHE.get_or_init(|| RwLock::new(StatCacheState::default()))
}

/// Configure the cache directory where `files-stat-v1.bin` is lazily loaded and
/// atomically updated with racy-clean `(canonical_path, FileStamp) -> (text_hash, raw_imports)`
/// entries so warm `heather check` and `heather build` subprocesses skip SHA-256
/// hashing and `parse_imports` across unchanged files.
pub fn set_stat_cache_dir(dir: &Path) {
    if let Ok(guard) = stat_cache().read()
        && guard.dir.as_deref() == Some(dir)
    {
        return;
    }
    flush_stat_manifest();
    if let Ok(mut guard) = stat_cache().write()
        && guard.dir.as_deref() != Some(dir)
    {
        guard.dir = Some(dir.to_path_buf());
        guard.loaded_for = None;
        guard.entries.clear();
        guard.evicted.clear();
        guard.dirty = false;
    }
}

fn put_u32(out: &mut Vec<u8>, n: usize) -> bool {
    let Ok(v) = u32::try_from(n) else { return false };
    out.extend_from_slice(&v.to_le_bytes());
    true
}

fn put_str(out: &mut Vec<u8>, s: &str) -> bool {
    if !put_u32(out, s.len()) { return false; }
    out.extend_from_slice(s.as_bytes());
    true
}

fn take_u32(data: &mut &[u8]) -> Option<u32> {
    Some(u32::from_le_bytes(data.split_off(..4)?.try_into().ok()?))
}

fn take_str<'a>(data: &mut &'a [u8]) -> Option<&'a str> {
    let len = take_u32(data)? as usize;
    std::str::from_utf8(data.split_off(..len)?).ok()
}

fn encode_stat_manifest(entries: &HashMap<PathBuf, StatManifestEntry>) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + entries.len() * 144);
    out.extend_from_slice(STAT_MANIFEST_MAGIC);
    out.push(STAT_PLATFORM_TAG);
    let count_pos = out.len();
    out.extend_from_slice(&0u32.to_le_bytes());
    let mut written = 0u32;
    let mut scratch = Vec::new();
    for (path, entry) in entries {
        let Some(path_str) = path.to_str() else { continue };
        scratch.clear();
        if !put_str(&mut scratch, path_str) { continue; }
        if !entry.stamp.encode(&mut scratch) { continue; }
        scratch.extend_from_slice(&entry.hash);
        if !put_u32(&mut scratch, entry.raw_imports.len()) { continue; }
        let mut ok = true;
        for (parts, span) in entry.raw_imports.iter() {
            scratch.extend_from_slice(&span.start.to_le_bytes());
            scratch.extend_from_slice(&span.end.to_le_bytes());
            if !put_u32(&mut scratch, parts.len()) {
                ok = false;
                break;
            }
            for p in parts {
                if !put_str(&mut scratch, p) {
                    ok = false;
                    break;
                }
            }
            if !ok { break; }
        }
        if ok && let Some(next_written) = written.checked_add(1) {
            out.extend_from_slice(&scratch);
            written = next_written;
        }
    }
    out[count_pos..count_pos + 4].copy_from_slice(&written.to_le_bytes());
    let sum = store::checksum(&out);
    out.extend_from_slice(&sum.to_le_bytes());
    out
}

fn decode_stat_manifest(bytes: &[u8]) -> Option<HashMap<PathBuf, StatManifestEntry>> {
    if bytes.len() < 8 + 1 + 4 + 8 { return None; }
    let (body, sum_bytes) = bytes.split_last_chunk::<8>()?;
    if store::checksum(body) != u64::from_le_bytes(*sum_bytes) {
        return None;
    }
    if &body[..8] != STAT_MANIFEST_MAGIC || body[8] != STAT_PLATFORM_TAG {
        return None;
    }
    let mut data = &body[9..];
    let count = take_u32(&mut data)? as usize;
    if count > MAX_STAT_MANIFEST_ENTRIES * 2 {
        return None;
    }
    let mut map = HashMap::with_capacity_and_hasher(count, Default::default());
    for _ in 0..count {
        let path_str = take_str(&mut data)?;
        let stamp = FileStamp::decode(&mut data)?;
        let hash: [u8; 32] = data.split_off(..32)?.try_into().ok()?;
        let imp_count = take_u32(&mut data)? as usize;
        if imp_count > 65536 { return None; }
        let mut imports = Vec::with_capacity(imp_count);
        for _ in 0..imp_count {
            let start = take_u32(&mut data)?;
            let end = take_u32(&mut data)?;
            let part_count = take_u32(&mut data)? as usize;
            if part_count > 1024 { return None; }
            let mut parts = Vec::with_capacity(part_count);
            for _ in 0..part_count {
                parts.push(take_str(&mut data)?.to_owned());
            }
            imports.push((parts, Span { start, end }));
        }
        map.insert(
            PathBuf::from(path_str),
            StatManifestEntry { stamp, hash, raw_imports: imports.into() },
        );
    }
    data.is_empty().then_some(map)
}

fn read_stat_manifest(path: &Path) -> Option<HashMap<PathBuf, StatManifestEntry>> {
    let meta = fs::symlink_metadata(path).ok()?;
    if !meta.is_file() || meta.len() > MAX_STAT_MANIFEST_BYTES {
        return None;
    }
    let bytes = fs::read(path).ok()?;
    decode_stat_manifest(&bytes)
}

fn ensure_stat_manifest_loaded() {
    let dir = {
        let Ok(guard) = stat_cache().read() else { return };
        let Some(dir) = &guard.dir else { return };
        if guard.loaded_for.as_ref() == Some(dir) {
            return;
        }
        dir.clone()
    };
    let loaded = read_stat_manifest(&dir.join(STAT_MANIFEST_FILE)).unwrap_or_default();
    if let Ok(mut guard) = stat_cache().write()
        && guard.dir.as_ref() == Some(&dir)
        && guard.loaded_for.as_ref() != Some(&dir)
    {
        if guard.entries.is_empty() && guard.evicted.is_empty() {
            guard.entries = loaded;
        } else {
            for (k, v) in loaded {
                if !guard.evicted.contains(&k) {
                    guard.entries.entry(k).or_insert(v);
                }
            }
        }
        guard.loaded_for = Some(dir);
    }
}

fn flush_stat_manifest() {
    {
        let Ok(guard) = stat_cache().read() else { return };
        if guard.dir.is_none() || !guard.dirty {
            return;
        }
    }
    let (dir, bytes) = {
        let Ok(mut guard) = stat_cache().write() else { return };
        if !guard.dirty {
            return;
        }
        let Some(dir) = guard.dir.clone() else {
            guard.dirty = false;
            return;
        };
        guard.dirty = false;
        if let Some(existing) = read_stat_manifest(&dir.join(STAT_MANIFEST_FILE)) {
            for (k, v) in existing {
                if !guard.evicted.contains(&k) {
                    guard.entries.entry(k).or_insert(v);
                }
            }
        }
        guard.evicted.clear();
        if guard.entries.len() > MAX_STAT_MANIFEST_ENTRIES {
            let mut keep = false;
            guard.entries.retain(|_, _| {
                keep = !keep;
                keep
            });
        }
        (dir, encode_stat_manifest(&guard.entries))
    };
    let _ = write_stat_manifest_atomic(&dir, &bytes);
}

fn write_stat_manifest_atomic(dir: &Path, bytes: &[u8]) -> io::Result<()> {
    fs::create_dir_all(dir)?;
    static NEXT_TMP: AtomicU64 = AtomicU64::new(0);
    let tmp = dir.join(format!(
        "{STAT_MANIFEST_FILE}.{}.{}.tmp",
        std::process::id(),
        NEXT_TMP.fetch_add(1, Ordering::Relaxed),
    ));
    let target = dir.join(STAT_MANIFEST_FILE);
    let mut f = fs::File::options().write(true).create_new(true).open(&tmp)?;
    let res = (|| {
        f.write_all(bytes)?;
        fs::rename(&tmp, &target)
    })();
    if res.is_err() {
        let _ = fs::remove_file(&tmp);
    }
    res
}

fn parse_raw_imports(text: &str) -> (Arc<[RawImport]>, Vec<(Span, String)>) {
    if text.len() > u32::MAX as usize {
        return (Arc::from([]), Vec::new());
    }
    let ast = syntax::parse_imports(text);
    let errors = ast.errors.iter().map(|e| (e.span, e.describe(text))).collect();
    let mut imports = Vec::new();
    for &id in &ast.roots {
        if let Item::Import(parts) = &ast[id].kind.item {
            let names = parts.iter().map(|n| ast[n.kind].to_owned()).collect();
            imports.push((names, ast[id].span));
        }
    }
    (imports.into(), errors)
}

fn read_disk_source_deferred(path: &Path, now: SystemTime) -> io::Result<(Arc<CachedDiskSource>, CacheUpdate)> {
    let meta = fs::metadata(path)?;
    let stamp = FileStamp::of(&meta);
    let clean = stamp.is_racy_clean(now);
    if clean
        && let Ok(guard) = disk_cache().read()
        && let Some(hit) = guard.get(path)
        && hit.stamp == stamp
    {
        return Ok((Arc::clone(hit), CacheUpdate::None));
    }
    let manifest_hit = if clean {
        stat_cache().read().ok().and_then(|guard| {
            let entry = guard.entries.get(path)?;
            (entry.stamp == stamp).then(|| (entry.hash, Arc::clone(&entry.raw_imports)))
        })
    } else {
        None
    };
    let text = fs::read_to_string(path)?;
    let clean = clean && text.len() as u64 == stamp.len;
    if clean && text.len() <= u32::MAX as usize
        && let Some((hash, raw_imports)) = manifest_hit
    {
        let entry = Arc::new(CachedDiskSource {
            stamp,
            text,
            hash,
            raw_imports,
            parse_errors: Vec::new(),
        });
        return Ok((Arc::clone(&entry), CacheUpdate::FromManifest(path.to_path_buf(), entry)));
    }
    let hash = super::digest(text.as_bytes());
    let (raw_imports, parse_errors) = parse_raw_imports(&text);
    let entry = Arc::new(CachedDiskSource { stamp, text, hash, raw_imports, parse_errors });
    let update = if clean {
        CacheUpdate::FreshClean(path.to_path_buf(), Arc::clone(&entry))
    } else {
        CacheUpdate::Evict(path.to_path_buf())
    };
    Ok((entry, update))
}

fn apply_cache_updates(updates: impl IntoIterator<Item = CacheUpdate>) {
    let mut mem_inserts: Vec<(PathBuf, Arc<CachedDiskSource>)> = Vec::new();
    let mut mem_evicts: Vec<PathBuf> = Vec::new();
    let mut stat_inserts: Vec<(PathBuf, StatManifestEntry)> = Vec::new();
    let mut stat_evicts: Vec<PathBuf> = Vec::new();
    for upd in updates {
        match upd {
            CacheUpdate::None => {}
            CacheUpdate::FromManifest(path, entry) => {
                mem_inserts.push((path, entry));
            }
            CacheUpdate::FreshClean(path, entry) => {
                if entry.parse_errors.is_empty() && entry.text.len() <= u32::MAX as usize {
                    stat_inserts.push((
                        path.clone(),
                        StatManifestEntry {
                            stamp: entry.stamp,
                            hash: entry.hash,
                            raw_imports: Arc::clone(&entry.raw_imports),
                        },
                    ));
                } else {
                    stat_evicts.push(path.clone());
                }
                mem_inserts.push((path, entry));
            }
            CacheUpdate::Evict(path) => {
                mem_evicts.push(path.clone());
                stat_evicts.push(path);
            }
        }
    }

    let need_mem_write = !mem_inserts.is_empty()
        || (!mem_evicts.is_empty()
            && disk_cache().read().is_ok_and(|g| mem_evicts.iter().any(|p| g.contains_key(p))));
    if need_mem_write && let Ok(mut guard) = disk_cache().write() {
        for p in &mem_evicts {
            guard.remove(p);
        }
        if !mem_inserts.is_empty() {
            if guard.len().saturating_add(mem_inserts.len()) > MAX_DISK_CACHE_ENTRIES {
                let mut keep = false;
                guard.retain(|_, _| {
                    keep = !keep;
                    keep
                });
                if guard.len().saturating_add(mem_inserts.len()) > MAX_DISK_CACHE_ENTRIES {
                    guard.clear();
                }
            }
            for (path, entry) in mem_inserts {
                guard.insert(path, entry);
            }
        }
    }

    let need_stat_write = stat_cache().read().is_ok_and(|g| {
        g.dir.is_some()
            && (!stat_inserts.is_empty() || stat_evicts.iter().any(|p| g.entries.contains_key(p)))
    });
    if need_stat_write && let Ok(mut guard) = stat_cache().write()
        && guard.dir.is_some()
    {
        for p in stat_evicts {
            if guard.entries.remove(&p).is_some() {
                guard.evicted.insert(p);
                guard.dirty = true;
            }
        }
        for (path, entry) in stat_inserts {
            guard.evicted.remove(&path);
            let unchanged = guard.entries.get(&path).is_some_and(|old| {
                old.stamp == entry.stamp && old.hash == entry.hash
            });
            if !unchanged {
                guard.entries.insert(path, entry);
                guard.dirty = true;
            }
        }
    }
}

fn frame_from_disk_deferred(
    roots: &Roots,
    path: PathBuf,
    overlays: &BTreeMap<PathBuf, String>,
    cache: Option<&CanonCache>,
    now: SystemTime,
) -> Result<(Frame, CacheUpdate), Result<String, io::Error>> {
    if let Some(overlay) = overlays.get(&path) {
        return frame_cached(roots, path, overlay.clone(), cache)
            .map(|f| (f, CacheUpdate::None))
            .map_err(Ok);
    }
    let (cached, update) = read_disk_source_deferred(&path, now).map_err(Err)?;
    if cached.text.len() > u32::MAX as usize {
        apply_cache_updates([update]);
        return Err(Ok(format!("{}: source exceeds 32-bit span limit", path.display())));
    }
    let mut refused = cached.parse_errors.clone();
    let mut pending = Vec::with_capacity(cached.raw_imports.len());
    for (names_owned, span) in cached.raw_imports.iter() {
        let names: Vec<&str> = names_owned.iter().map(String::as_str).collect();
        match resolve_import_cached(roots, &path, &names, cache) {
            Ok(resolved) => pending.push((resolved, *span)),
            Err(reason) => refused.push((*span, reason)),
        }
    }
    let name = module_name(roots, &path);
    Ok((
        Frame {
            file: Source {
                library: roots.in_library(&path),
                entry: false,
                path,
                text: cached.text.clone(),
                name,
                imports: Vec::new(),
                refused,
                cached_hash: OnceLock::from(cached.hash),
            },
            pending: pending.into_iter(),
        },
        update,
    ))
}

fn frame_from_disk(
    roots: &Roots,
    path: PathBuf,
    overlays: &BTreeMap<PathBuf, String>,
    cache: Option<&CanonCache>,
) -> Result<Frame, Result<String, io::Error>> {
    let (frame, update) = frame_from_disk_deferred(roots, path, overlays, cache, SystemTime::now())?;
    apply_cache_updates([update]);
    Ok(frame)
}

fn frame(roots: &Roots, path: PathBuf, text: String) -> Result<Frame, String> {
    frame_cached(roots, path, text, None)
}

fn frame_cached(roots: &Roots, path: PathBuf, text: String, cache: Option<&CanonCache>) -> Result<Frame, String> {
    if text.len() > u32::MAX as usize {
        return Err(format!(
            "{}: source exceeds 32-bit span limit",
            path.display()
        ));
    }
    let hash = super::digest(text.as_bytes());
    let ast = syntax::parse_imports(&text);
    let mut refused: Vec<_> = ast.errors.iter().map(|e| (e.span, e.describe(&text))).collect();
    let mut pending = Vec::new();
    for &id in &ast.roots {
        let Item::Import(parts) = &ast[id].kind.item else {
            continue;
        };
        let span = ast[id].span;
        let names: Vec<_> = parts.iter().map(|n| ast[n.kind]).collect();
        match resolve_import_cached(roots, &path, &names, cache) {
            Ok(resolved) => pending.push((resolved, span)),
            Err(reason) => refused.push((span, reason)),
        }
    }
    let name = module_name(roots, &path);
    Ok(Frame {
        file: Source {
            library: roots.in_library(&path),
            entry: false,
            path,
            text,
            name,
            imports: Vec::new(),
            refused,
            cached_hash: OnceLock::from(hash),
        },
        pending: pending.into_iter(),
    })
}

/// Discovery result for an open editor buffer: resolved upstream modules (using
/// unsaved overlays where present), direct import names/spans, and any import
/// resolution errors in the open buffer itself.
pub struct OverlayDiscovery {
    pub entry_path: PathBuf,
    pub module_name: String,
    pub upstream: Vec<Source>,
    pub direct_imports: Vec<(String, Span)>,
    pub errors: Vec<(Span, String)>,
}

fn canonical_entry(path: &Path) -> Result<PathBuf, String> {
    if let Ok(canon) = path.canonicalize() {
        return Ok(canon);
    }
    let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or(Path::new("."));
    let name = path.file_name().ok_or_else(|| format!("{}: expected file name", path.display()))?;
    Ok(canonical(parent)?.join(name))
}

/// Discover upstream imports of an open editor buffer, reading unsaved buffers
/// from `overlays` before disk. Invalid import lines are reported in `errors`
/// without preventing other imports from resolving.
pub fn discover_for_editor(
    entry: &Path,
    text: &str,
    ast: &syntax::Ast<'_>,
    roots: &Roots,
    overlays: &BTreeMap<PathBuf, String>,
) -> Result<OverlayDiscovery, String> {
    let roots = roots.canonical()?;
    let entry_path = canonical_entry(entry)?;
    let entry_name = module_name(&roots, &entry_path);
    if text.len() > u32::MAX as usize {
        return Ok(OverlayDiscovery {
            entry_path,
            module_name: entry_name,
            upstream: Vec::new(),
            direct_imports: Vec::new(),
            errors: vec![(Span { start: 0, end: 0 }, "source exceeds 32-bit span limit".into())],
        });
    }
    let mut direct_imports = Vec::new();
    let mut errors = Vec::new();
    let mut found = Search::new(roots.clone())?;
    found.visited.insert(entry_path.clone(), Some(0));
    let mut seen_direct = Vec::new();
    for &id in &ast.roots {
        let Item::Import(parts) = &ast[id].kind.item else {
            break;
        };
        let span = ast[id].span;
        let names: Vec<_> = parts.iter().map(|n| ast[n.kind]).collect();
        match resolve_import(&roots, &entry_path, &names) {
            Ok(resolved) => {
                let dep_name = module_name(&roots, &resolved);
                if resolved == entry_path {
                    errors.push((span, format!("import cycle: {entry_name} -> {entry_name}")));
                    continue;
                }
                seen_direct.push((resolved, dep_name, span));
            }
            Err(reason) => errors.push((span, reason)),
        }
    }
    for (resolved, dep_name, span) in seen_direct {
        match found.visited.get(&resolved) {
            Some(None) => {
                direct_imports.push((dep_name, span));
                continue;
            }
            Some(Some(_)) => {
                errors.push((span, format!("import cycle: {entry_name} -> {dep_name}")));
                continue;
            }
            None => {}
        }
        let child = match frame_from_disk(&roots, resolved.clone(), overlays, Some(&found.canon)) {
            Ok(frame) => frame,
            Err(Ok(err)) => {
                errors.push((span, err));
                continue;
            }
            Err(Err(e)) => {
                errors.push((span, format!("cannot read {}: {e}", resolved.display())));
                continue;
            }
        };
        let saved_order_len = found.order.len();
        let saved_visited = found.visited.clone();
        match found.visit_with_overlays(child, &entry_name, overlays) {
            Ok(()) => direct_imports.push((dep_name, span)),
            Err(err) => {
                found.order.truncate(saved_order_len);
                found.visited = saved_visited;
                errors.push((span, err));
            }
        }
    }
    flush_stat_manifest();
    Ok(OverlayDiscovery {
        entry_path,
        module_name: entry_name,
        upstream: found.order,
        direct_imports,
        errors,
    })
}

fn escapes(root: &Path) -> String { format!("import escapes root {}, the folder where imports start", root.display()) }

fn canonical(path: &Path) -> Result<PathBuf, String> {
    path.canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))
}

/// The entry is a filesystem path. Bare imports start at root, which defaults
/// to the entry directory. Canonical paths coalesce symlink and relative aliases.
pub fn discover(entry: &Path, root: Option<&Path>, text: String) -> Result<Vec<Source>, String> {
    let entry = canonical(entry)?;
    let root = match root {
        Some(dir) => canonical(dir)?,
        None => entry.parent().ok_or("expected entry file")?.to_owned(),
    };
    let mut found = Search::new(root.as_path().into())?;
    let mut first = frame(&found.roots, entry, text)?;
    first.file.entry = true;
    let res = found.visit(first);
    flush_stat_manifest();
    res?;
    Ok(found.order)
}

/// Several entries as one list. Each file is read once.
pub fn discover_all(entries: &[&Path], roots: impl Into<Roots>) -> Result<Vec<Source>, String> {
    Ok(Search::start(entries, roots)?.into_files())
}

/// The same, also with files that have an import that leads nowhere.
pub fn discover_every(entries: &[&Path], roots: impl Into<Roots>) -> Result<Vec<Source>, String> {
    Ok(discover_entries(entries, Search { every: true, ..Search::new(roots.into())? })?.into_files())
}

fn discover_entries(entries: &[&Path], mut found: Search) -> Result<Search, String> {
    let roots = &found.roots;
    let canon = &found.canon;
    let empty_overlays = BTreeMap::new();
    let now = SystemTime::now();
    let results = super::schedule::map(entries, |entry| {
        let resolved = canonical_cached(entry, Some(canon)).map_err(|e| format!("{}: {e}", entry.display()))?;
        let (mut f, upd) = match frame_from_disk_deferred(roots, resolved, &empty_overlays, Some(canon), now) {
            Ok(pair) => pair,
            Err(Ok(msg)) => return Err(msg),
            Err(Err(e)) => return Err(format!("{}: {e}", entry.display())),
        };
        f.file.entry = true;
        Ok((f, upd))
    });
    // The first error is the one that reading them in turn would find.
    let mut first = None;
    let mut order = Vec::new();
    let mut updates = Vec::with_capacity(results.len());
    for res in results {
        match res {
            Ok((frame, upd)) => {
                updates.push(upd);
                if first.is_none() {
                    order.push(frame.file.path.clone());
                    found.read.insert(frame.file.path.clone(), frame);
                }
            }
            Err(e) => {
                if first.is_none() {
                    first = Some(e);
                }
            }
        }
    }
    apply_cache_updates(updates);
    for path in order {
        // Another entry may have imported it.
        if let Some(frame) = found.read.remove(&path)
            && let Err(e) = found.visit(frame)
        {
            flush_stat_manifest();
            return Err(e);
        }
    }
    flush_stat_manifest();
    first.map_or(Ok(found), Err)
}

/// One search in import order. A build can inspect its files before
/// choosing more entries. Start a new search to see edits.
pub struct Search {
    roots: Roots,
    /// Go on after a file with imports that lead nowhere.
    every: bool,
    /// Shared canonicalize() cache across all imports discovered in this search.
    canon: CanonCache,
    /// Files that were read before their turn. An entry stays here until
    /// something imports it.
    read: HashMap<PathBuf, Frame>,
    /// The place on the stack, or nothing once the file is in `order`.
    visited: HashMap<PathBuf, Option<usize>>,
    order: Vec<Source>,
}

impl Search {
    pub fn start(entries: &[&Path], roots: impl Into<Roots>) -> Result<Self, String> {
        discover_entries(entries, Self::new(roots.into())?)
    }

    pub fn files(&self) -> &[Source] { &self.order }
    pub fn into_files(self) -> Vec<Source> { self.order }

    /// As if `entry` had been last in the original list. An earlier
    /// import can itself become an entry. Keep its text and position.
    pub fn with_entry(mut self, entry: &Path) -> Result<Self, String> {
        let path = canonical_cached(entry, Some(&self.canon)).map_err(|e| format!("{}: {e}", entry.display()))?;
        if let Some(file) = self.order.iter_mut().find(|f| f.path == path) {
            file.entry = true;
            return Ok(self)
        }
        discover_entries(&[entry], self)
    }

    fn new(roots: Roots) -> Result<Self, String> {
        let roots = roots.canonical()?;
        ensure_stat_manifest_loaded();
        Ok(Self {
            roots,
            every: false,
            canon: CanonCache::new(HashMap::default()),
            read: HashMap::default(),
            visited: HashMap::default(),
            order: Vec::new(),
        })
    }

    fn visit(&mut self, entry: Frame) -> Result<(), String> {
        let empty = BTreeMap::new();
        self.visit_inner(entry, None, &empty)
    }

    fn visit_with_overlays(&mut self, entry: Frame, root_name: &str, overlays: &BTreeMap<PathBuf, String>) -> Result<(), String> {
        self.visit_inner(entry, Some(root_name), overlays)
    }

    /// Read what a file imports on all cores. One that can't be read is left
    /// for its turn, which says what is wrong and where.
    fn read_ahead(&mut self, entry: &Frame, overlays: &BTreeMap<PathBuf, String>) {
        let mut next = entry.paths();
        loop {
            next.sort_unstable();
            next.dedup();
            next.retain(|path| !self.visited.contains_key(path) && !self.read.contains_key(path));
            if next.is_empty() { return }
            let roots = &self.roots;
            let canon = &self.canon;
            let now = SystemTime::now();
            let loaded = super::schedule::map(&next, |path| {
                frame_from_disk_deferred(roots, path.clone(), overlays, Some(canon), now).ok()
            });
            let mut frames = Vec::with_capacity(loaded.len());
            let mut updates = Vec::with_capacity(loaded.len());
            for (frame, upd) in loaded.into_iter().flatten() {
                frames.push(frame);
                updates.push(upd);
            }
            apply_cache_updates(updates);
            next = frames.iter().flat_map(Frame::paths).collect();
            self.read.extend(frames.into_iter().map(|frame| (frame.file.path.clone(), frame)));
        }
    }

    fn accept(&self, file: &Source) -> Result<(), String> {
        match file.refused.first() {
            Some((span, message)) if !self.every => Err(diagnostic(&label(&file.path), &file.text, *span, message)),
            _ => Ok(()),
        }
    }

    fn visit_inner(&mut self, entry: Frame, root_name: Option<&str>, overlays: &BTreeMap<PathBuf, String>) -> Result<(), String> {
        self.accept(&entry.file)?;
        self.read_ahead(&entry, overlays);
        let base = usize::from(root_name.is_some());
        self.visited.insert(entry.file.path.clone(), Some(base));
        let mut stack = vec![entry];
        while let Some(top) = stack.last_mut() {
            let Some((path, span)) = top.pending.next() else {
                let file = stack.pop().unwrap().file;
                self.visited.insert(file.path.clone(), None);
                self.order.push(file);
                continue;
            };
            let name = module_name(&self.roots, &path);
            top.file.imports.push(name.clone());
            match self.visited.get(&path) {
                Some(None) => continue,
                Some(Some(index)) => {
                    let mut chain: Vec<&str> = Vec::new();
                    if *index == 0 && let Some(root) = root_name {
                        chain.push(root);
                    }
                    let start = index.saturating_sub(base);
                    chain.extend(stack[start..].iter().map(|f| f.file.name.as_str()));
                    chain.push(&name);
                    if root_name.is_some() && *index == 0 {
                        return Err(format!("import cycle: {}", chain.join(" -> ")));
                    }
                    let file = &stack.last().unwrap().file;
                    return Err(diagnostic(
                        &label(&file.path),
                        &file.text,
                        span,
                        &format!("import cycle: {}", chain.join(" -> ")),
                    ));
                }
                None => {
                    let child = match self.read.remove(&path) {
                        Some(frame) => frame,
                        None => match frame_from_disk(&self.roots, path.clone(), overlays, Some(&self.canon)) {
                            Ok(frame) => frame,
                            Err(Ok(err)) => return Err(err),
                            Err(Err(e)) => {
                                return Err(diagnostic(
                                    &label(&top.file.path),
                                    &top.file.text,
                                    span,
                                    &format!("cannot read {}: {e}", path.display()),
                                ));
                            }
                        },
                    };
                    self.accept(&child.file)?;
                    self.visited.insert(path, Some(base + stack.len()));
                    stack.push(child);
                }
            }
        }
        Ok(())
    }
}

pub(super) fn current_dir_canon() -> Option<PathBuf> {
    std::env::current_dir().ok().and_then(|dir| dir.canonicalize().ok())
}

pub(super) fn label_with_cwd(path: &Path, cwd: Option<&Path>) -> String {
    cwd.and_then(|dir| path.strip_prefix(dir).ok().map(Path::to_owned))
        .unwrap_or_else(|| path.to_owned())
        .to_string_lossy()
        .into_owned()
}

/// Prefer a path relative to the working directory.
pub fn label(path: &Path) -> String {
    label_with_cwd(path, current_dir_canon().as_deref())
}

/// The line and the column of a byte in a source, both counted from 1.
pub fn position(source: &str, at: usize) -> (usize, usize) {
    let before = &source[..source.floor_char_boundary(at)];
    (before.matches('\n').count() + 1, before.rsplit('\n').next().unwrap().chars().count() + 1)
}

fn render_excerpt(source: &str, span: Span, marker: char) -> (usize, usize, String) {
    let start = source.floor_char_boundary(span.start as usize);
    let before = &source[..start];
    let (line, col) = position(source, start);
    let prefix = before.rsplit('\n').next().unwrap();
    let text = source[start - prefix.len()..].lines().next().unwrap_or("");
    let pad: String = prefix
        .chars()
        .map(|c| if c == '\t' { c } else { ' ' })
        .collect();
    let end = source.floor_char_boundary(span.end as usize).max(start);
    let width = source[start..end]
        .lines()
        .next()
        .unwrap_or("")
        .chars()
        .count()
        .max(1);
    (line, col, format!("{text}\n{pad}{}", marker.to_string().repeat(width)))
}

/// Further lines of the message, such as a goal and its context, follow the
/// excerpt so that the location and its source stay together.
pub fn diagnostic(path: &str, source: &str, span: Span, message: &str) -> String {
    diagnostic_with_notes(path, source, span, message, &[])
}

/// Like [`diagnostic`], also rendering secondary spanned `note:` excerpts right
/// beneath the primary location (before any trailing detail/help lines).
pub fn diagnostic_with_notes(
    path: &str,
    source: &str,
    span: Span,
    message: &str,
    notes: &[(Span, String)],
) -> String {
    let (message, details) = message
        .split_once('\n')
        .map_or((message, String::new()), |(m, rest)| (m, format!("\n{rest}")));
    let (line, col, excerpt) = render_excerpt(source, span, '^');
    let mut out = format!("{path}:{line}:{col}: error: {message}\n{excerpt}");
    for (nspan, nmsg) in notes {
        if nspan.end > 0 {
            let (nline, ncol, nexcerpt) = render_excerpt(source, *nspan, '-');
            out += &format!("\n{path}:{nline}:{ncol}: note: {nmsg}\n{nexcerpt}");
        } else {
            out += &format!("\n  note: {nmsg}");
        }
    }
    out += &details;
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn racy_clean_guard_and_overwrite_eviction() {
        let base = UNIX_EPOCH + Duration::from_secs(10_000);
        #[cfg(unix)]
        {
            let aged = FileStamp { len: 16, unix: (9_997, 0, 9_997, 0, 1, 1) };
            let exact_2s = FileStamp { len: 16, unix: (9_998, 0, 9_998, 0, 1, 1) };
            let fresh_ctime = FileStamp { len: 16, unix: (9_000, 0, 9_999, 0, 1, 1) };
            let future = FileStamp { len: 16, unix: (10_005, 0, 10_005, 0, 1, 1) };
            assert!(aged.is_racy_clean(base));
            assert!(!exact_2s.is_racy_clean(base));
            assert!(!fresh_ctime.is_racy_clean(base));
            assert!(!future.is_racy_clean(base));
        }

        let dir = std::env::temp_dir().join(format!("k1-files-racy-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let a = dir.join("a.hthr");
        let b = dir.join("b.hthr");
        let c = dir.join("c.hthr");
        fs::write(&b, "fn one -> Nat { 1 }").unwrap();
        fs::write(&c, "fn two -> Nat { 2 }").unwrap();
        fs::write(&a, "import b;\nfn x -> Nat { 1 }").unwrap();
        let canon_a = a.canonicalize().unwrap();

        // Simulate an already-cached aged entry, then overwrite `a` with same byte length
        // right away (< 2s old) and verify fresh read + cache eviction.
        let future_now = SystemTime::now() + Duration::from_secs(10);
        let (cached_v1, upd_v1) = read_disk_source_deferred(&canon_a, future_now).unwrap();
        apply_cache_updates([upd_v1]);
        assert!(disk_cache().read().unwrap().contains_key(&canon_a));
        assert_eq!(cached_v1.raw_imports[0].0, vec!["b".to_owned()]);

        fs::write(&a, "import c;\nfn x -> Nat { 2 }").unwrap();
        let files = discover_all(&[a.as_path()], dir.as_path()).unwrap();
        let found_a = files.iter().find(|s| s.name == "a").unwrap();
        assert_eq!(found_a.imports, vec!["c".to_owned()]);
        assert!(found_a.text.contains("{ 2 }"));
        assert!(!disk_cache().read().unwrap().contains_key(&canon_a));

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn stat_manifest_round_trip_and_corruption_recovery() {
        let dir = std::env::temp_dir().join(format!("k1-files-stat-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        let file = dir.join("mod_a.hthr");
        fs::write(&file, "import b::c;\nfn f -> Nat { 0 }").unwrap();
        let canon = file.canonicalize().unwrap();

        let future_now = SystemTime::now() + Duration::from_secs(10);
        let (src, upd) = read_disk_source_deferred(&canon, future_now).unwrap();
        assert!(matches!(upd, CacheUpdate::FreshClean(..)));
        let mut map = HashMap::default();
        map.insert(
            canon.clone(),
            StatManifestEntry {
                stamp: src.stamp,
                hash: src.hash,
                raw_imports: Arc::clone(&src.raw_imports),
            },
        );
        let encoded = encode_stat_manifest(&map);
        let decoded = decode_stat_manifest(&encoded).unwrap();
        assert_eq!(decoded.len(), 1);
        let got = &decoded[&canon];
        assert_eq!(got.stamp, src.stamp);
        assert_eq!(got.hash, src.hash);
        assert_eq!(got.raw_imports.as_ref(), src.raw_imports.as_ref());

        // Corrupting checksum or truncating safely returns None.
        let mut damaged = encoded.clone();
        *damaged.last_mut().unwrap() ^= 0x55;
        assert!(decode_stat_manifest(&damaged).is_none());
        assert!(decode_stat_manifest(&encoded[..encoded.len() - 1]).is_none());
        assert!(decode_stat_manifest(b"wrong").is_none());

        let _ = fs::remove_dir_all(&dir);
    }
}

