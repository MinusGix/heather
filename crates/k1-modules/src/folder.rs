//! One folder in the cache for each version of the checker. Every change to
//! its sources makes a new one, so those of older versions are deleted, except
//! the last few. People who go back to another branch find its results.
//!
//! A process keeps a shared lock on `lock` in the folder that it uses. Only who
//! gets the exclusive one deletes a folder. The time when `lock` was changed
//! says when the folder was last used.
use super::*;
use std::{fs::File, path::PathBuf, time::SystemTime};

/// How many folders of other versions stay.
const KEEP: usize = 2;
const LOCK: &str = "lock";
const LIBRARY_LOCK: &str = "library.lock";
const PARTS: [&str; 3] = ["segments", "receipts", "answers"];
const PREFIX: &str = "checker-";

/// Where this version of the checker keeps its results in a cache.
pub fn folder(cache: &Path) -> PathBuf { cache.join(format!("{PREFIX}{}", hex(&digest(KEY)[..16]))) }

/// The part of it with what was worked out before.
pub(super) fn answers(cache: &Path) -> PathBuf { folder(cache).join(PARTS[2]) }

/// The part of it that says which files were checked.
pub(super) fn receipts(cache: &Path) -> PathBuf { folder(cache).join(PARTS[1]) }

fn hex(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn is_hex(s: &str) -> bool { s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) }

/// A folder in use. Nobody deletes it before this is dropped.
#[derive(Debug)]
pub(super) struct Folder {
    pub segments: PathBuf,
    pub receipts: PathBuf,
    pub answers: PathBuf,
    pack: OnceLock<Arc<pack::PackStore>>,
    _lock: Option<File>,
}

/// The folders of a check, in the project's cache and in the library's.
#[derive(Debug)]
pub(super) struct Folders { own: Folder, library: Option<Folder> }

impl Folders {
    pub fn open(caches: Caches<'_>) -> Result<Self> {
        let library = (caches.own != caches.library).then(|| Folder::open(caches.library)).transpose()?;
        Ok(Self { own: Folder::open(caches.own)?, library })
    }

    /// What the kernel has worked out. All projects share that, as they share the library.
    pub fn answers(&self) -> &Path { &self.library.as_ref().unwrap_or(&self.own).answers }

    pub fn of(&self, file: &super::File<'_>) -> &Folder { self.library.as_ref().filter(|_| file.library).unwrap_or(&self.own) }

    pub fn own_receipts(&self) -> &Path { &self.own.receipts }

    pub fn library_receipts(&self) -> Option<&Path> { self.library.as_ref().map(|f| f.receipts.as_path()) }

    pub fn flush_packs(&self) -> Result<()> {
        self.own.flush_pack()?;
        if let Some(lib) = &self.library { lib.flush_pack()?; }
        Ok(())
    }
}

impl Folder {
    /// Creates what is missing, and deletes the folders of older versions.
    pub fn open(cache: &Path) -> Result<Self> {
        let dir = folder(cache);
        let lock = hold(&dir)?;
        let [segments, receipts, answers] = PARTS.map(|part| dir.join(part));
        for dir in [&segments, &receipts, &answers] { fs::create_dir_all(dir)? }
        // Failing to delete something is no reason to fail a check.
        if lock.is_some() { let _ = sweep(cache, &dir); }
        Ok(Self { segments, receipts, answers, pack: OnceLock::new(), _lock: lock })
    }

    pub fn pack(&self) -> &Arc<pack::PackStore> {
        self.pack.get_or_init(|| pack::PackStore::open(&self.segments))
    }

    pub fn flush_pack(&self) -> Result<()> {
        if let Some(pack) = self.pack.get() { pack.flush_index()?; }
        Ok(())
    }
}

/// Exclusive lock on checking shared compiler/library modules in a cache folder,
/// held while the first concurrent process populates the cache so others wait.
#[derive(Debug)]
pub struct LibraryLock {
    _folder: Option<File>,
    _lock: Option<File>,
}

/// Wait for any concurrent first-time library check on this cache folder to
/// finish, then hold an exclusive lock until the returned guard is dropped.
/// Holds a shared lock on the folder so sweeping cannot remove it meanwhile.
pub fn lock_library(cache: &Path) -> Result<LibraryLock> {
    let dir = folder(cache);
    let folder_lock = hold(&dir)?;
    let path = dir.join(LIBRARY_LOCK);
    let lock = match File::options().create(true).truncate(false).write(true).open(&path) {
        Ok(lock) if lock.lock().is_ok() => Some(lock),
        _ => None,
    };
    Ok(LibraryLock { _folder: folder_lock, _lock: lock })
}

/// Lock the folder and note that it is used. Without a lock, as on a file system
/// that has none or can't be written, the folder still works. Nobody can delete it then, either,
/// since that takes the same lock.
fn hold(dir: &Path) -> Result<Option<File>> {
    let path = dir.join(LOCK);
    loop {
        match fs::create_dir_all(dir) {
            // It was there, and was deleted before `create_dir_all` could see that it is a folder.
            // Something else with this name stays an error.
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists && fs::symlink_metadata(dir).map_or(true, |m| m.is_dir()) => continue,
            made => made?,
        }
        let lock = match File::options().create(true).truncate(false).write(true).open(&path) {
            Ok(lock) => lock,
            // Deleted since the line above.
            Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
            Err(_) => return Ok(None),
        };
        if lock.lock_shared().is_err() { return Ok(None) }
        // Somebody may have deleted the folder while this was waiting.
        if !is_at(&lock, &path) { continue }
        let _ = lock.set_modified(SystemTime::now());
        return Ok(Some(lock))
    }
}

/// Whether the open file is still the one with this name.
#[cfg(unix)]
fn is_at(file: &File, path: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let id = |m: &fs::Metadata| (m.dev(), m.ino());
    matches!((file.metadata(), fs::symlink_metadata(path)), (Ok(a), Ok(b)) if id(&a) == id(&b))
}
/// Nothing is deleted here.
#[cfg(not(unix))]
fn is_at(_: &File, _: &Path) -> bool { true }

#[cfg(not(unix))]
fn sweep(_: &Path, _: &Path) -> Result<()> { Ok(()) }

/// Delete the folders of other versions, but for those used last.
#[cfg(unix)]
fn sweep(cache: &Path, own: &Path) -> Result<()> {
    let mut others = vec![];
    for entry in fs::read_dir(cache)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(id) = name.to_str().and_then(|name| name.strip_prefix(PREFIX)) else { continue };
        if id.len() != 32 || !is_hex(id) || !entry.file_type()?.is_dir() || entry.path() == own { continue }
        let Ok(lock) = fs::symlink_metadata(entry.path().join(LOCK)) else { continue };
        if lock.is_file() { others.push((lock.modified()?, entry.path())) }
    }
    others.sort();
    others.truncate(others.len().saturating_sub(KEEP));
    others.iter().try_for_each(|(used, dir)| delete(dir, *used))
}

/// Delete what a checker wrote into this folder, unless somebody uses it or has
/// since `used`. Anything else in there stays, and so does the folder then.
#[cfg(unix)]
fn delete(dir: &Path, used: SystemTime) -> Result<()> {
    let path = dir.join(LOCK);
    let Ok(lock) = File::options().write(true).open(&path) else { return Ok(()) };
    if lock.try_lock().is_err() || !is_at(&lock, &path) || lock.metadata()?.modified()? != used { return Ok(()) }
    for part in PARTS.map(|part| dir.join(part)) {
        // Never follow a link.
        if !fs::symlink_metadata(&part).is_ok_and(|m| m.is_dir()) { continue }
        for entry in fs::read_dir(&part)? {
            let entry = entry?;
            if entry.file_type()?.is_file() && entry.file_name().to_str().is_some_and(is_ours) { fs::remove_file(entry.path())?; }
        }
        let _ = fs::remove_dir(&part);
    }
    let library_lock = dir.join(LIBRARY_LOCK);
    if fs::symlink_metadata(&library_lock).is_ok_and(|m| m.is_file()) {
        let _ = fs::remove_file(&library_lock);
    }
    if let Ok(entries) = fs::read_dir(dir) {
        for entry in entries.flatten() {
            if entry.file_type().is_ok_and(|t| t.is_file())
                && entry.file_name().to_str().is_some_and(|n| n == "files-stat-v1.bin" || (n.starts_with("files-stat-v1.bin.") && n.ends_with(".tmp")))
            {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    // Last, since who waits for the lock looks whether it is still there.
    fs::remove_file(&path)?;
    let _ = fs::remove_dir(dir);
    Ok(())
}

/// Whether the cache gives files such names: a hash and an ending, with another
/// hash or the numbers of a file being written between them.
#[cfg(unix)]
fn is_ours(name: &str) -> bool {
    if pack::parse_pack_filename(name).is_some() { return true }
    let parts: Vec<_> = name.split('.').collect();
    let hash = |s: &str| matches!(s.len(), 32 | 64) && is_hex(s);
    let number = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    match parts[..] {
        ["receipts", "idx" | "tail" | "lock"] | ["segments", "idx" | "lock"] => true,
        ["receipts" | "segments", process, count, "tmp"] => number(process) && number(count),
        [key, "k1s" | "k1r" | "k1t" | "k1a" | "k1b"] | [key, "old", "k1s"] => hash(key),
        [key, delta, "k1r"] => hash(key) && hash(delta),
        [key, process, count, "tmp"] => hash(key) && number(process) && number(count),
        [key, delta, process, count, "tmp"] => hash(key) && hash(delta) && number(process) && number(count),
        _ => false,
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::time::Duration;

    struct Cache(PathBuf);
    impl Cache {
        fn new(name: &str) -> Self {
            let dir = std::env::temp_dir().join(format!("k1-folder-{name}-{}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }
        /// The folder of another version, last used `age` minutes ago.
        fn other(&self, id: char, age: u64) -> PathBuf {
            let dir = self.0.join(format!("{PREFIX}{}", id.to_string().repeat(32)));
            for part in PARTS { fs::create_dir_all(dir.join(part)).unwrap() }
            let (a, b) = ("a".repeat(64), "b".repeat(64));
            for name in [
                format!("{a}.k1s"), format!("{a}.old.k1s"), format!("{a}.k1r"), format!("{a}.{b}.k1r"),
                format!("{a}.7.0.tmp"), format!("{a}.{b}.7.1.tmp"),
                "segments.idx".into(), "segments.lock".into(), "segments.7.0.tmp".into(),
                format!("seg-{}.k1p", "1".repeat(16)), format!("proof-{}.k1p", "2".repeat(16)),
            ] {
                fs::write(dir.join("segments").join(name), "old").unwrap();
            }
            for name in [format!("{}.k1t", "c".repeat(32)), "receipts.idx".into(), "receipts.tail".into(), "receipts.lock".into(), "receipts.7.0.tmp".into()] {
                fs::write(dir.join("receipts").join(name), "old").unwrap();
            }
            fs::write(dir.join("answers").join(format!("{a}.k1a")), "old").unwrap();
            let lock = File::create(dir.join(LOCK)).unwrap();
            lock.set_modified(SystemTime::now() - Duration::from_secs(60 * age)).unwrap();
            dir
        }
    }
    impl Drop for Cache {
        fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
    }

    #[test]
    fn only_the_last_versions_stay() {
        let c = Cache::new("last");
        let [oldest, old, last, before] = [('1', 40), ('2', 30), ('3', 10), ('4', 20)].map(|(id, age)| c.other(id, age));
        let own = Folder::open(&c.0).unwrap();
        assert!(!oldest.exists() && !old.exists() && last.exists() && before.exists());
        assert!(own.segments.is_dir() && own.receipts.is_dir());
        // Using one makes it the last.
        drop(hold(&before).unwrap());
        c.other('5', 5);
        drop(Folder::open(&c.0).unwrap());
        assert!(!last.exists() && before.exists());
    }

    #[test]
    fn a_check_uses_the_library_s_folder_too() {
        let (own, library) = (Cache::new("own"), Cache::new("library"));
        let old = [&own, &library].map(|c| ['1', '2', '3'].map(|id| c.other(id, 40))[0].clone());
        let used = Folders::open(Caches { own: &own.0, library: &library.0 }).unwrap();
        // Each cache is swept, and nobody can delete the folder in use.
        assert!(old.iter().all(|dir| !dir.exists()));
        for cache in [&own, &library] {
            let lock = File::options().write(true).open(folder(&cache.0).join(LOCK)).unwrap();
            assert!(lock.try_lock().is_err());
        }
        drop(used);
        let same = Folders::open(Caches::from(&own.0)).unwrap();
        assert!(same.library.is_none());
    }

    #[test]
    fn a_folder_in_use_stays() {
        let c = Cache::new("used");
        let old = c.other('1', 40);
        for id in ['2', '3'] { c.other(id, 1); }
        // As another process does, before it notes that it uses the folder.
        let user = File::open(old.join(LOCK)).unwrap();
        user.lock_shared().unwrap();
        drop(Folder::open(&c.0).unwrap());
        assert!(old.join("receipts").join(format!("{}.k1t", "c".repeat(32))).exists());
        drop(user);
        drop(Folder::open(&c.0).unwrap());
        assert!(!old.exists());
    }

    #[test]
    fn nothing_else_is_deleted() {
        let c = Cache::new("else");
        let old = c.other('1', 40);
        for id in ['2', '3'] { c.other(id, 1); }
        // Not from the cache, inside of a folder and beside it.
        let mine = [old.join("segments/notes.txt"), old.join("mine.k1s"), c.0.join("segments/a.k1s"), c.0.join("checker-notes/lock"),
            c.0.join(format!("{PREFIX}{}/no lock here", "9".repeat(32)))];
        for path in &mine {
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, "mine").unwrap();
        }
        // Links go nowhere.
        let elsewhere = c.0.join("elsewhere");
        fs::create_dir_all(elsewhere.join("segments")).unwrap();
        fs::write(elsewhere.join(LOCK), "").unwrap();
        let kept = elsewhere.join("segments").join(format!("{}.k1s", "d".repeat(64)));
        fs::write(&kept, "mine").unwrap();
        std::os::unix::fs::symlink(&elsewhere, c.0.join(format!("{PREFIX}{}", "8".repeat(32)))).unwrap();
        let linked = c.other('7', 50);
        fs::remove_dir_all(linked.join("segments")).unwrap();
        std::os::unix::fs::symlink(elsewhere.join("segments"), linked.join("segments")).unwrap();

        drop(Folder::open(&c.0).unwrap());
        for path in mine.iter().chain([&kept]) { assert!(path.exists(), "{}", path.display()) }
        assert_eq!(fs::read_dir(old.join("segments")).unwrap().count(), 1);
        assert!(!old.join("receipts").exists());
    }

    #[test]
    fn a_file_in_the_place_of_a_folder_is_an_error() {
        let c = Cache::new("file");
        let (file, link) = (c.0.join("file"), c.0.join("link"));
        fs::write(&file, "mine").unwrap();
        std::os::unix::fs::symlink(c.0.join("nowhere"), &link).unwrap();
        for place in [file, link] { assert_eq!(hold(&place).unwrap_err().kind(), io::ErrorKind::AlreadyExists) }
    }

    /// Many threads use and delete the same few folders. Nobody may lose a file
    /// while holding its folder. The locks belong to open files, so threads
    /// meet in the same way as processes.
    #[test]
    fn nobody_loses_a_folder_that_they_hold() {
        let c = Cache::new("race");
        let dirs = ['1', '2', '3'].map(|id| c.other(id, 0));
        std::thread::scope(|s| {
            for t in 0..8 {
                let (dirs, cache) = (&dirs, &c.0);
                s.spawn(move || for i in 0..300 {
                    let dir = &dirs[(t + i) % 3];
                    if t % 2 == 0 {
                        let _lock = hold(dir).unwrap().unwrap();
                        let segments = dir.join("segments");
                        fs::create_dir_all(&segments).unwrap();
                        let file = segments.join(format!("{t}{}.k1s", "e".repeat(63)));
                        fs::write(&file, "new").unwrap();
                        std::thread::yield_now();
                        assert_eq!(fs::read_to_string(&file).unwrap(), "new");
                    } else if let Ok(used) = fs::metadata(dir.join(LOCK)).and_then(|m| m.modified()) {
                        let _ = delete(dir, used);
                        assert!(cache.exists());
                    }
                });
            }
        });
    }

    #[test]
    fn library_lock_serializes_and_is_swept() {
        use std::sync::atomic::{AtomicUsize, Ordering};
        let c = Cache::new("lib-lock");
        let active = AtomicUsize::new(0);
        let peak = AtomicUsize::new(0);
        std::thread::scope(|s| {
            for _ in 0..4 {
                let (cache, active, peak) = (&c.0, &active, &peak);
                s.spawn(move || {
                    let _guard = lock_library(cache).unwrap();
                    let now = active.fetch_add(1, Ordering::SeqCst) + 1;
                    peak.fetch_max(now, Ordering::SeqCst);
                    std::thread::sleep(Duration::from_millis(15));
                    active.fetch_sub(1, Ordering::SeqCst);
                });
            }
        });
        assert_eq!(peak.load(Ordering::SeqCst), 1);
        let old = c.other('1', 40);
        fs::write(old.join(LIBRARY_LOCK), "").unwrap();
        for id in ['2', '3'] { c.other(id, 1); }
        drop(Folder::open(&c.0).unwrap());
        assert!(!old.exists());
    }
}
