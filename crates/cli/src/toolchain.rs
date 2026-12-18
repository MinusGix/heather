//! Toolchain discovery and version pinning
//! (docs/infrastructure/projects-and-packaging-design.md §7–§8).
//!
//! One implementation of:
//! - where the shipped Heather library tree (`std`, `lang`, `native`, `c0`,
//!   `kernel_model`) lives on disk: `HEATHER_LIB_DIR` →
//!   `<exe>/../share/heather/lib` → sentinel-gated `<cwd>/lib`;
//! - version and version-range parsing (`"0.1.0"`, `"=0.1.0"`, `"0.1"`,
//!   `"0.1.*"`, `"^0.1.0"`, `"~0.1.0"`, `">=0.1, <0.2"`);
//! - `heather-toolchain` file discovery and pin agreement checking against
//!   `heather.toml` and the running binary version.
//!
//! Zero dependencies (`issues/dependency-policy.md`).

use std::fmt;
use std::path::{Path, PathBuf};

use crate::args::CliError;

/// Environment variable overriding the shipped library root.
pub const ENV_LIB_DIR: &str = "HEATHER_LIB_DIR";

/// Optional Lean-style single-line toolchain pin file.
pub const TOOLCHAIN_FILE: &str = "heather-toolchain";

/// This binary's version (`Cargo.toml` `workspace.package.version`).
pub const VERSION: &str = env!("CARGO_PKG_VERSION");

/// Files whose presence under `<cwd>/lib` identifies a Heather library tree
/// (as opposed to an unrelated project's `lib/` directory).
pub const CWD_SENTINELS: &[&str] = &[
    "native/function_ir/function_ir_compile.hthr",
    "std/core/logic.hthr",
];

/// Where a discovered library root came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LibSource {
    Env,
    Installed,
    Cwd,
}

impl LibSource {
    pub fn describe(self) -> &'static str {
        match self {
            LibSource::Env => ENV_LIB_DIR,
            LibSource::Installed => "installed layout (<exe>/../share/heather/lib)",
            LibSource::Cwd => "working-directory lib/",
        }
    }
}

/// A discovered Heather library root directory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LibRoot {
    pub root: PathBuf,
    pub source: LibSource,
}

/// Resolve `path` relative to `cwd` if it is not already absolute.
pub fn resolve_in(cwd: &Path, path: &Path) -> PathBuf {
    if path.is_absolute() {
        path.to_path_buf()
    } else {
        cwd.join(path)
    }
}

/// The installed sibling library layout `<exe>/../share/heather/lib`.
pub fn installed_lib_dir(exe: Option<&Path>) -> Option<PathBuf> {
    exe.and_then(|p| p.parent())
        .and_then(|bin| bin.parent())
        .map(|prefix| prefix.join("share").join("heather").join("lib"))
}

/// The installed sibling read-only toolchain cache layout
/// `<exe>/../share/heather/cache`.
pub fn installed_cache_dir(exe: Option<&Path>) -> Option<PathBuf> {
    exe.and_then(|p| p.parent())
        .and_then(|bin| bin.parent())
        .map(|prefix| prefix.join("share").join("heather").join("cache"))
}

/// Return the shipped read-only toolchain cache directory if it exists.
pub fn discover_toolchain_cache(exe: Option<&Path>) -> Option<PathBuf> {
    let dir = installed_cache_dir(exe)?;
    dir.is_dir().then_some(dir)
}

/// Locate the Heather library root using the shared discovery order:
/// 1. `HEATHER_LIB_DIR` (when `read_env` is true)
/// 2. `<exe>/../share/heather/lib`
/// 3. `<cwd>/lib` (only when a Heather sentinel file exists beneath it)
pub fn discover_lib_root(cwd: &Path, read_env: bool) -> Option<LibRoot> {
    let env_dir = if read_env {
        std::env::var_os(ENV_LIB_DIR)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    } else {
        None
    };
    let exe = std::env::current_exe().ok();
    discover_lib_root_with(cwd, env_dir.as_deref(), exe.as_deref())
}

/// Deterministic form of [`discover_lib_root`] for tests and callers that
/// supply `env_dir` and `exe` explicitly.
pub fn discover_lib_root_with(
    cwd: &Path,
    env_dir: Option<&Path>,
    exe: Option<&Path>,
) -> Option<LibRoot> {
    if let Some(dir) = env_dir.filter(|p| !p.as_os_str().is_empty()) {
        let root = resolve_in(cwd, dir);
        if root.is_dir() {
            return Some(LibRoot { root, source: LibSource::Env });
        }
    }
    if let Some(dir) = installed_lib_dir(exe)
        && dir.is_dir()
    {
        return Some(LibRoot { root: dir, source: LibSource::Installed });
    }
    let cwd_lib = cwd.join("lib");
    if cwd_lib.is_dir() && CWD_SENTINELS.iter().any(|sub| cwd_lib.join(sub).exists()) {
        return Some(LibRoot { root: cwd_lib, source: LibSource::Cwd });
    }
    None
}

/// The library search roots provided by a discovered Heather library root:
/// `<root>/std` first (for flat-stem stdlib imports), then `<root>` (for
/// `lang`, `native`, `c0`, `kernel_model`). All shipped library trees are
/// exposed (`docs/infrastructure/projects-and-packaging-design.md` §7.2).
pub fn lib_search_roots(lib_root: &Path) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let std_dir = lib_root.join("std");
    if std_dir.is_dir() {
        out.push(std_dir);
    }
    if lib_root.is_dir() && !out.iter().any(|p| p == lib_root) {
        out.push(lib_root.to_path_buf());
    }
    out
}

/// The canonicalized standard-library directory (`<lib_root>/std`), used to
/// apply `LintProfile::Stdlib` even when running outside the Heather checkout.
pub fn stdlib_dir(cwd: &Path) -> Option<PathBuf> {
    if let Some(found) = discover_lib_root(cwd, true) {
        let std_dir = found.root.join("std");
        if std_dir.is_dir() {
            return std_dir.canonicalize().ok();
        }
    }
    cwd.join("lib/std").canonicalize().ok()
}

// ---------------------------------------------------------------------------
// Version parsing and range matching.
// ---------------------------------------------------------------------------

/// A semantic version `major.minor.patch` (ignoring optional `-pre` / `+build`
/// metadata for range comparisons in v0.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Version {
    pub major: u64,
    pub minor: u64,
    pub patch: u64,
}

impl Version {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let s = raw.trim().strip_prefix('v').unwrap_or(raw.trim());
        let core = s.split(['-', '+']).next().unwrap_or(s);
        let parts: Vec<&str> = core.split('.').collect();
        if parts.is_empty() || parts.len() > 3 || parts.iter().any(|p| p.is_empty()) {
            return Err(format!("`{raw}` is not a valid version (expected `major.minor.patch`)"));
        }
        let num = |p: &str| {
            p.parse::<u64>()
                .map_err(|_| format!("`{raw}` is not a valid version: `{p}` is not a number"))
        };
        let major = num(parts[0])?;
        let minor = if parts.len() >= 2 { num(parts[1])? } else { 0 };
        let patch = if parts.len() >= 3 { num(parts[2])? } else { 0 };
        Ok(Version { major, minor, patch })
    }

    pub fn current() -> Version {
        Version::parse(VERSION).expect("CARGO_PKG_VERSION is valid semver")
    }
}

impl fmt::Display for Version {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}.{}.{}", self.major, self.minor, self.patch)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Op {
    Eq,
    Gt,
    Gte,
    Lt,
    Lte,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Comparator {
    op: Op,
    version: Version,
}

impl Comparator {
    fn matches(self, v: Version) -> bool {
        match self.op {
            Op::Eq => v == self.version,
            Op::Gt => v > self.version,
            Op::Gte => v >= self.version,
            Op::Lt => v < self.version,
            Op::Lte => v <= self.version,
        }
    }
}

/// A version requirement: exact (`"0.1.0"`, `"=0.1.0"`), prefix/wildcard
/// (`"0.1"`, `"0.1.*"`, `"0"`, `"*"`), caret (`"^0.1.0"`), tilde (`"~0.1.0"`),
/// or comma-separated comparators (`">=0.1, <0.2"`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VersionReq {
    raw: String,
    comparators: Vec<Comparator>,
}

impl VersionReq {
    pub fn parse(raw: &str) -> Result<Self, String> {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            return Err("version pin is empty".into());
        }
        let mut comparators = Vec::new();
        for piece in trimmed.split(',') {
            let p = piece.trim();
            if p.is_empty() {
                return Err(format!("`{raw}` has an empty version comparator"));
            }
            push_comparators(&mut comparators, p, raw)?;
        }
        Ok(VersionReq { raw: trimmed.to_string(), comparators })
    }

    pub fn raw(&self) -> &str {
        &self.raw
    }

    pub fn matches(&self, v: Version) -> bool {
        self.comparators.iter().all(|c| c.matches(v))
    }
}

impl fmt::Display for VersionReq {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.raw)
    }
}

fn push_comparators(out: &mut Vec<Comparator>, spec: &str, full: &str) -> Result<(), String> {
    if spec == "*" {
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix(">=") {
        let v = parse_partial(rest.trim(), full)?.0;
        out.push(Comparator { op: Op::Gte, version: v });
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix("<=") {
        let (v, count) = parse_partial(rest.trim(), full)?;
        match count {
            1 => out.push(Comparator { op: Op::Lt, version: Version { major: v.major + 1, minor: 0, patch: 0 } }),
            2 => out.push(Comparator { op: Op::Lt, version: Version { major: v.major, minor: v.minor + 1, patch: 0 } }),
            _ => out.push(Comparator { op: Op::Lte, version: v }),
        }
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix('>') {
        let (v, count) = parse_partial(rest.trim(), full)?;
        match count {
            1 => out.push(Comparator { op: Op::Gte, version: Version { major: v.major + 1, minor: 0, patch: 0 } }),
            2 => out.push(Comparator { op: Op::Gte, version: Version { major: v.major, minor: v.minor + 1, patch: 0 } }),
            _ => out.push(Comparator { op: Op::Gt, version: v }),
        }
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix('<') {
        let v = parse_partial(rest.trim(), full)?.0;
        out.push(Comparator { op: Op::Lt, version: v });
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix('=') {
        let (v, count) = parse_partial(rest.trim(), full)?;
        if count == 3 {
            out.push(Comparator { op: Op::Eq, version: v });
        } else {
            push_prefix(out, v, count);
        }
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix('^') {
        let (v, count) = parse_partial(rest.trim(), full)?;
        out.push(Comparator { op: Op::Gte, version: v });
        let upper = if v.major > 0 || count == 1 {
            Version { major: v.major + 1, minor: 0, patch: 0 }
        } else if v.minor > 0 || count == 2 {
            Version { major: 0, minor: v.minor + 1, patch: 0 }
        } else {
            Version { major: 0, minor: 0, patch: v.patch + 1 }
        };
        out.push(Comparator { op: Op::Lt, version: upper });
        return Ok(());
    }
    if let Some(rest) = spec.strip_prefix('~') {
        let (v, count) = parse_partial(rest.trim(), full)?;
        out.push(Comparator { op: Op::Gte, version: v });
        let upper = match count {
            1 => Version { major: v.major + 1, minor: 0, patch: 0 },
            _ => Version { major: v.major, minor: v.minor + 1, patch: 0 },
        };
        out.push(Comparator { op: Op::Lt, version: upper });
        return Ok(());
    }
    let (v, count) = parse_partial(spec, full)?;
    if count == 3 {
        out.push(Comparator { op: Op::Eq, version: v });
    } else {
        push_prefix(out, v, count);
    }
    Ok(())
}

fn push_prefix(out: &mut Vec<Comparator>, v: Version, count: usize) {
    out.push(Comparator { op: Op::Gte, version: v });
    let upper = match count {
        1 => Version { major: v.major + 1, minor: 0, patch: 0 },
        2 => Version { major: v.major, minor: v.minor + 1, patch: 0 },
        _ => Version { major: v.major, minor: v.minor, patch: v.patch + 1 },
    };
    out.push(Comparator { op: Op::Lt, version: upper });
}

/// Parses `1`, `1.*`, `1.2`, `1.2.*`, or `1.2.3`, returning `(version, concrete_segments)`.
fn parse_partial(raw: &str, full: &str) -> Result<(Version, usize), String> {
    let s = raw.strip_prefix('v').unwrap_or(raw);
    let core = s.split(['-', '+']).next().unwrap_or(s);
    let parts: Vec<&str> = core.split('.').collect();
    if parts.is_empty() || parts.len() > 3 || parts.iter().any(|p| p.is_empty()) {
        return Err(format!("`{full}` is not a valid version requirement"));
    }
    let mut nums = [0u64; 3];
    let mut concrete = 0usize;
    let mut saw_star = false;
    for (i, part) in parts.iter().enumerate() {
        if *part == "*" || *part == "x" || *part == "X" {
            saw_star = true;
            continue;
        }
        if saw_star {
            return Err(format!("`{full}` has a digit after `*`"));
        }
        nums[i] = part
            .parse::<u64>()
            .map_err(|_| format!("`{full}` is not a valid version requirement: `{part}` is not a number"))?;
        concrete += 1;
    }
    if concrete == 0 {
        return Err(format!("`{full}` is not a valid version requirement"));
    }
    Ok((Version { major: nums[0], minor: nums[1], patch: nums[2] }, concrete))
}

// ---------------------------------------------------------------------------
// `heather-toolchain` file discovery and pin agreement.
// ---------------------------------------------------------------------------

/// Find the nearest `heather-toolchain` file above `cwd`.
pub fn find_toolchain_file(cwd: &Path) -> Option<PathBuf> {
    let start = if cwd.is_absolute() {
        cwd.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(cwd)
    };
    let mut dir = Some(start.as_path());
    while let Some(d) = dir {
        let candidate = d.join(TOOLCHAIN_FILE);
        if candidate.is_file() {
            return Some(candidate);
        }
        dir = d.parent();
    }
    None
}

/// Read the nearest `heather-toolchain` file above `cwd`, returning `(path, raw_pin)`.
pub fn read_toolchain_file(cwd: &Path) -> Result<Option<(PathBuf, String)>, CliError> {
    let Some(file) = find_toolchain_file(cwd) else {
        return Ok(None);
    };
    let text = std::fs::read_to_string(&file).map_err(|e| {
        CliError::new("cli/bad-config", format!("{}: cannot read it: {e}", file.display()))
    })?;
    let mut pin: Option<String> = None;
    for (idx, line) in text.lines().enumerate() {
        let clean = line.split('#').next().unwrap_or("").trim();
        if clean.is_empty() {
            continue;
        }
        if pin.is_some() {
            return Err(CliError::new(
                "cli/bad-config",
                format!("{}:{}: `heather-toolchain` takes a single version or range line", file.display(), idx + 1),
            ));
        }
        pin = Some(clean.to_string());
    }
    let Some(raw) = pin else {
        return Err(CliError::new(
            "cli/bad-config",
            format!("{}: `heather-toolchain` is empty", file.display()),
        ));
    };
    VersionReq::parse(&raw).map_err(|msg| {
        CliError::new("cli/bad-config", format!("{}: {msg}", file.display()))
    })?;
    Ok(Some((file, raw)))
}

/// Verify that any `heather.toml` pin and `heather-toolchain` pin agree with
/// each other and with `current`.
pub fn check_version_pin(
    project_pin: Option<(&Path, &str)>,
    file_pin: Option<(&Path, &str)>,
    current: Version,
) -> Result<(), CliError> {
    if let (Some((pf, pv)), Some((tf, tv))) = (project_pin, file_pin)
        && pv.trim() != tv.trim()
    {
        let mut err = CliError::new(
            "cli/toolchain-mismatch",
            format!(
                "conflicting Heather version pins: {} says `{}` and {} says `{}`",
                pf.display(),
                pv.trim(),
                tf.display(),
                tv.trim()
            ),
        );
        err.helps.push("update both files to agree, or remove the redundant pin".into());
        return Err(err);
    }
    let Some((file, raw)) = project_pin.or(file_pin) else {
        return Ok(());
    };
    let req = VersionReq::parse(raw).map_err(|msg| {
        CliError::new("cli/bad-config", format!("{}: {msg}", file.display()))
    })?;
    if !req.matches(current) {
        let mut err = CliError::new(
            "cli/toolchain-mismatch",
            format!(
                "this Heather is `{current}`, but {} pins `{}`",
                file.display(),
                req.raw()
            ),
        );
        err.notes.push("pass `--ignore-toolchain` to run with this Heather anyway".into());
        return Err(err);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn version_parsing_and_ranges() {
        let v = |s| Version::parse(s).unwrap();
        let req = |s| VersionReq::parse(s).unwrap();

        assert!(req("0.1.0").matches(v("0.1.0")));
        assert!(!req("0.1.0").matches(v("0.1.1")));
        assert!(req("=0.1.0").matches(v("0.1.0")));
        assert!(req("0.1").matches(v("0.1.0")));
        assert!(req("0.1").matches(v("0.1.9")));
        assert!(!req("0.1").matches(v("0.2.0")));
        assert!(req("0.1.*").matches(v("0.1.4")));
        assert!(!req("0.1.*").matches(v("0.2.0")));
        assert!(req("^0.1.2").matches(v("0.1.5")));
        assert!(!req("^0.1.2").matches(v("0.1.1")));
        assert!(!req("^0.1.2").matches(v("0.2.0")));
        assert!(req("^1.2.3").matches(v("1.9.0")));
        assert!(!req("^1.2.3").matches(v("2.0.0")));
        assert!(req("~0.1.2").matches(v("0.1.9")));
        assert!(!req("~0.1.2").matches(v("0.2.0")));
        assert!(req(">=0.1, <0.2").matches(v("0.1.7")));
        assert!(!req(">=0.1, <0.2").matches(v("0.2.0")));
        assert!(req("*").matches(v("9.9.9")));
        assert!(VersionReq::parse("").is_err());
        assert!(VersionReq::parse("0.*.1").is_err());
    }

    #[test]
    fn pin_agreement_and_mismatch() {
        let cur = Version::parse("0.1.2").unwrap();
        let pf = Path::new("heather.toml");
        let tf = Path::new("heather-toolchain");
        assert!(check_version_pin(Some((pf, "0.1")), Some((tf, "0.1")), cur).is_ok());
        assert!(check_version_pin(Some((pf, ">=0.1, <0.2")), None, cur).is_ok());
        let conflict = check_version_pin(Some((pf, "0.1.0")), Some((tf, "0.2.0")), cur).unwrap_err();
        assert_eq!(conflict.code, "cli/toolchain-mismatch");
        assert!(conflict.message.contains("conflicting"), "{}", conflict.message);
        let mismatch = check_version_pin(Some((pf, "0.2.0")), None, cur).unwrap_err();
        assert_eq!(mismatch.code, "cli/toolchain-mismatch");
        assert!(mismatch.message.contains("0.1.2"), "{}", mismatch.message);
    }

    #[test]
    fn lib_root_discovery_order() {
        let tmp = std::env::temp_dir().join(format!("heather-toolchain-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);
        let cwd = tmp.join("project");
        let env_lib = tmp.join("env-lib");
        let prefix = tmp.join("prefix");
        let installed = prefix.join("share/heather/lib");
        let exe = prefix.join("bin/heather");
        std::fs::create_dir_all(cwd.join("lib/std/core")).unwrap();
        std::fs::write(cwd.join("lib/std/core/logic.hthr"), "").unwrap();
        std::fs::create_dir_all(&installed).unwrap();
        std::fs::create_dir_all(&env_lib).unwrap();

        let got = discover_lib_root_with(&cwd, Some(&env_lib), Some(&exe)).unwrap();
        assert_eq!(got.source, LibSource::Env);
        assert_eq!(got.root, env_lib);

        let got = discover_lib_root_with(&cwd, None, Some(&exe)).unwrap();
        assert_eq!(got.source, LibSource::Installed);
        assert_eq!(got.root, installed);

        let got = discover_lib_root_with(&cwd, None, None).unwrap();
        assert_eq!(got.source, LibSource::Cwd);
        assert_eq!(got.root, cwd.join("lib"));

        let _ = std::fs::remove_dir_all(&tmp);
    }
}
