//! `heather cache`: inspect and prune the unified cross-version cache store
//! (docs/infrastructure/projects-and-packaging-design.md §7.3, §12).
//!
//! - `heather cache status [--json]` reports the writable cache directory (and
//!   where it came from), any read-only shipped toolchain cache, and file/byte
//!   counts for each store (`entries-v1.tsv`, `entries-v1.d/`, `modules-v1/`,
//!   `decl-records/`).
//! - `heather cache prune [--max-age-days <n>] [--max-size <size>] [--dry-run]`
//!   removes stale files older than `<n>` days (default 30) from the writable
//!   cache only, and if `--max-size` is set, evicts oldest unpinned entries
//!   until the writable cache is at or below that byte budget. Never touches
//!   `.latest` / `.src` pointers or images named by `.latest`, and never
//!   writes to the read-only toolchain cache.

use std::collections::HashSet;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

use crate::args::json;
use crate::toolchain;

/// Counts for one cache subdirectory or file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Bucket {
    pub name: &'static str,
    pub files: usize,
    pub bytes: u64,
}

#[derive(Clone, Debug)]
pub struct Status {
    pub writable_dir: PathBuf,
    pub writable_source: &'static str,
    pub readonly_dir: Option<PathBuf>,
    pub buckets: Vec<Bucket>,
}

impl Status {
    pub fn total_files(&self) -> usize {
        self.buckets.iter().map(|b| b.files).sum()
    }

    pub fn total_bytes(&self) -> u64 {
        self.buckets.iter().map(|b| b.bytes).sum()
    }

    pub fn render_human(&self) -> String {
        let mut out = String::new();
        out.push_str(&format!(
            "cache-dir       {} ({})\n",
            self.writable_dir.display(),
            self.writable_source
        ));
        match &self.readonly_dir {
            Some(ro) => out.push_str(&format!("toolchain-cache {} (read-only)\n", ro.display())),
            None => out.push_str("toolchain-cache none\n"),
        }
        if !self.writable_dir.exists() {
            out.push_str("status          empty (directory does not exist yet)\n");
            return out;
        }
        for b in &self.buckets {
            out.push_str(&format!(
                "  {:<16} {:>6} file{}  {}\n",
                b.name,
                b.files,
                if b.files == 1 { " " } else { "s" },
                fmt_bytes(b.bytes),
            ));
        }
        out.push_str(&format!(
            "total           {:>6} file{}  {}\n",
            self.total_files(),
            if self.total_files() == 1 { " " } else { "s" },
            fmt_bytes(self.total_bytes()),
        ));
        out
    }

    pub fn render_json(&self) -> String {
        let buckets = json::array(self.buckets.iter().map(|b| {
            json::object(&[
                ("name", json::string(b.name)),
                ("files", json::number(b.files)),
                ("bytes", json::number(b.bytes as usize)),
            ])
        }));
        json::object(&[
            ("writable_dir", json::string(&self.writable_dir.display().to_string())),
            ("writable_source", json::string(self.writable_source)),
            (
                "readonly_dir",
                match &self.readonly_dir {
                    Some(ro) => json::string(&ro.display().to_string()),
                    None => json::null(),
                },
            ),
            ("buckets", buckets),
            ("total_files", json::number(self.total_files())),
            ("total_bytes", json::number(self.total_bytes() as usize)),
        ])
    }
}

pub fn status(writable_dir: PathBuf, writable_source: &'static str) -> Status {
    let readonly_dir = toolchain::discover_toolchain_cache(std::env::current_exe().ok().as_deref());
    let buckets = vec![
        measure_file(&writable_dir, "entries-v1.tsv"),
        measure_dir(&writable_dir, "entries-v1.d"),
        measure_dir(&writable_dir, "modules-v1"),
        measure_dir(&writable_dir, "decl-records"),
    ];
    Status { writable_dir, writable_source, readonly_dir, buckets }
}

fn measure_file(root: &Path, name: &'static str) -> Bucket {
    let p = root.join(name);
    match std::fs::metadata(&p) {
        Ok(m) if m.is_file() => Bucket { name, files: 1, bytes: m.len() },
        _ => Bucket { name, files: 0, bytes: 0 },
    }
}

fn measure_dir(root: &Path, name: &'static str) -> Bucket {
    let mut bucket = Bucket { name, files: 0, bytes: 0 };
    let Ok(entries) = std::fs::read_dir(root.join(name)) else {
        return bucket;
    };
    for entry in entries.flatten() {
        let Ok(meta) = entry.metadata() else { continue };
        if meta.is_file() {
            bucket.files += 1;
            bucket.bytes = bucket.bytes.saturating_add(meta.len());
        }
    }
    bucket
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PruneReport {
    pub removed_files: usize,
    pub removed_bytes: u64,
    pub kept_files: usize,
    pub dry_run: bool,
}

impl PruneReport {
    pub fn render_human(&self, dir: &Path, max_age_days: u64, max_size: Option<u64>) -> String {
        let verb = if self.dry_run { "would remove" } else { "removed" };
        let limit = match max_size {
            Some(sz) => format!(
                "older than {max_age_days} day{}, max size {}",
                if max_age_days == 1 { "" } else { "s" },
                fmt_bytes(sz),
            ),
            None => format!(
                "older than {max_age_days} day{}",
                if max_age_days == 1 { "" } else { "s" },
            ),
        };
        format!(
            "cache prune ({}, {limit}): {verb} {} file{} ({}), kept {}\n",
            dir.display(),
            self.removed_files,
            if self.removed_files == 1 { "" } else { "s" },
            fmt_bytes(self.removed_bytes),
            self.kept_files,
        )
    }
}

/// Prune files older than `max_age_days` (and, if `max_size` is given, oldest
/// unpinned entries above that byte budget) from `modules-v1/` and
/// `decl-records/` inside `writable_dir`. Preserves `.latest`/`.src` pointers
/// and any `.hmi` named by a `.latest` pointer.
pub fn prune(writable_dir: &Path, max_age_days: u64, dry_run: bool) -> PruneReport {
    prune_with_max_size(writable_dir, max_age_days, None, dry_run)
}

pub fn prune_with_max_size(
    writable_dir: &Path,
    max_age_days: u64,
    max_size: Option<u64>,
    dry_run: bool,
) -> PruneReport {
    prune_at(
        writable_dir,
        Duration::from_secs(max_age_days.saturating_mul(86_400)),
        max_size,
        SystemTime::now(),
        dry_run,
    )
}

pub fn prune_at(
    writable_dir: &Path,
    max_age: Duration,
    max_size: Option<u64>,
    now: SystemTime,
    dry_run: bool,
) -> PruneReport {
    let mut report = PruneReport { dry_run, ..Default::default() };
    let mut candidates: Vec<(SystemTime, String, PathBuf, u64)> = Vec::new();
    let mut total_bytes: u64 = measure_file(writable_dir, "entries-v1.tsv").bytes
        .saturating_add(measure_dir(writable_dir, "entries-v1.d").bytes);

    // 1. Prune `modules-v1/`, pinning `.latest` pointers and their targets.
    let mods_dir = writable_dir.join("modules-v1");
    if mods_dir.is_dir() {
        let mut pinned: HashSet<String> = HashSet::new();
        if let Ok(entries) = std::fs::read_dir(&mods_dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().is_some_and(|e| e == "latest")
                    && let Ok(bytes) = std::fs::read(&path)
                    && bytes.len() == 32
                {
                    let mut key = [0u8; 32];
                    key.copy_from_slice(&bytes);
                    pinned.insert(format!("{}.hmi", heather_cache::sha256::hex(&key)));
                }
            }
        }
        prune_dir(
            &mods_dir,
            max_age,
            now,
            dry_run,
            &mut report,
            &mut candidates,
            &mut total_bytes,
            |name| {
                name.ends_with(".latest")
                    || name.ends_with(".src")
                    || name.starts_with('.')
                    || pinned.contains(name)
            },
        );
    }

    // 2. Prune `decl-records/`.
    let decl_dir = writable_dir.join("decl-records");
    if decl_dir.is_dir() {
        prune_dir(
            &decl_dir,
            max_age,
            now,
            dry_run,
            &mut report,
            &mut candidates,
            &mut total_bytes,
            |name| name.starts_with('.'),
        );
    }

    // 3. Enforce `--max-size` by evicting oldest unpinned entries first.
    if let Some(limit) = max_size
        && total_bytes > limit
    {
        candidates.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        for (_, _, path, len) in candidates {
            if total_bytes <= limit {
                break;
            }
            if dry_run || std::fs::remove_file(&path).is_ok() {
                total_bytes = total_bytes.saturating_sub(len);
                report.removed_files += 1;
                report.removed_bytes = report.removed_bytes.saturating_add(len);
                report.kept_files = report.kept_files.saturating_sub(1);
            }
        }
    }

    report
}

#[allow(clippy::too_many_arguments)]
fn prune_dir(
    dir: &Path,
    max_age: Duration,
    now: SystemTime,
    dry_run: bool,
    report: &mut PruneReport,
    candidates: &mut Vec<(SystemTime, String, PathBuf, u64)>,
    total_bytes: &mut u64,
    keep: impl Fn(&str) -> bool,
) {
    let Ok(entries) = std::fs::read_dir(dir) else { return };
    for entry in entries.flatten() {
        let path = entry.path();
        let Ok(meta) = entry.metadata() else { continue };
        if !meta.is_file() {
            continue;
        }
        let len = meta.len();
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if keep(&name_str) {
            *total_bytes = total_bytes.saturating_add(len);
            report.kept_files += 1;
            continue;
        }
        let mtime = meta.modified().unwrap_or(SystemTime::UNIX_EPOCH);
        let age = now.duration_since(mtime).unwrap_or(Duration::ZERO);
        if age >= max_age {
            if dry_run || std::fs::remove_file(&path).is_ok() {
                report.removed_files += 1;
                report.removed_bytes = report.removed_bytes.saturating_add(len);
            } else {
                *total_bytes = total_bytes.saturating_add(len);
                report.kept_files += 1;
            }
        } else {
            *total_bytes = total_bytes.saturating_add(len);
            report.kept_files += 1;
            candidates.push((mtime, name_str.into_owned(), path, len));
        }
    }
}

pub fn fmt_bytes(bytes: u64) -> String {
    const KIB: u64 = 1024;
    const MIB: u64 = 1024 * KIB;
    const GIB: u64 = 1024 * MIB;
    if bytes >= GIB {
        format!("{:.1} GiB", bytes as f64 / GIB as f64)
    } else if bytes >= MIB {
        format!("{:.1} MiB", bytes as f64 / MIB as f64)
    } else if bytes >= KIB {
        format!("{:.1} KiB", bytes as f64 / KIB as f64)
    } else {
        format!("{bytes} B")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn status_and_prune_respect_age_and_latest_pins() {
        let nonce = SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-cache-cmd-{nonce}"));
        let mods = dir.join("modules-v1");
        let decls = dir.join("decl-records");
        std::fs::create_dir_all(&mods).unwrap();
        std::fs::create_dir_all(&decls).unwrap();

        let pinned_key = [0x11u8; 32];
        let pinned_name = format!("{}.hmi", heather_cache::sha256::hex(&pinned_key));
        std::fs::write(mods.join("a.latest"), pinned_key).unwrap();
        std::fs::write(mods.join(&pinned_name), vec![1u8; 200]).unwrap();
        std::fs::write(mods.join("old.hmi"), vec![2u8; 500]).unwrap();
        std::fs::write(decls.join("old.hscc"), vec![3u8; 300]).unwrap();

        let st = status(dir.clone(), "test");
        assert_eq!(st.total_files(), 4);
        assert_eq!(st.total_bytes(), 32 + 200 + 500 + 300);

        // `now` far in the future so everything unpinned is eligible for pruning.
        let future = SystemTime::now() + Duration::from_secs(60 * 86_400);
        let dry = prune_at(&dir, Duration::from_secs(30 * 86_400), None, future, true);
        assert_eq!(dry.removed_files, 2);
        assert_eq!(dry.removed_bytes, 800);
        assert!(mods.join("old.hmi").is_file());

        // Size cap evicts oldest unpinned entries even when age limit does not.
        let sized_dry = prune_at(&dir, Duration::from_secs(365 * 86_400), Some(600), SystemTime::now(), true);
        assert!(sized_dry.removed_files >= 1);
        assert!(mods.join(&pinned_name).is_file());

        let real = prune_at(&dir, Duration::from_secs(30 * 86_400), None, future, false);
        assert_eq!(real.removed_files, 2);
        assert!(!mods.join("old.hmi").is_file());
        assert!(!decls.join("old.hscc").is_file());
        assert!(mods.join(&pinned_name).is_file(), "pinned image must survive prune");
        assert!(mods.join("a.latest").is_file(), ".latest pointer must survive prune");

        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn prune_max_size_evicts_oldest_first_and_keeps_pinned() {
        let nonce = SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("heather-cache-size-{nonce}"));
        let mods = dir.join("modules-v1");
        let decls = dir.join("decl-records");
        std::fs::create_dir_all(&mods).unwrap();
        std::fs::create_dir_all(&decls).unwrap();

        let pinned_key = [0x22u8; 32];
        let pinned_name = format!("{}.hmi", heather_cache::sha256::hex(&pinned_key));
        std::fs::write(mods.join("p.latest"), pinned_key).unwrap();
        std::fs::write(mods.join(&pinned_name), vec![1u8; 100]).unwrap();
        std::fs::write(decls.join("a.hscc"), vec![2u8; 300]).unwrap();
        std::thread::sleep(Duration::from_millis(15));
        std::fs::write(decls.join("b.hscc"), vec![3u8; 300]).unwrap();

        // Total is 32 + 100 + 300 + 300 = 732. Limit to 500 -> must drop oldest (`a.hscc`).
        let rep = prune_at(&dir, Duration::from_secs(365 * 86_400), Some(500), SystemTime::now(), false);
        assert_eq!(rep.removed_files, 1);
        assert_eq!(rep.removed_bytes, 300);
        assert!(!decls.join("a.hscc").is_file());
        assert!(decls.join("b.hscc").is_file());
        assert!(mods.join(&pinned_name).is_file());
        assert!(mods.join("p.latest").is_file());

        let _ = std::fs::remove_dir_all(&dir);
    }
}
