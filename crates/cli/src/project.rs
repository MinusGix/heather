//! `heather.toml`: standalone project manifest
//! (docs/infrastructure/projects-and-packaging-design.md §4–§5).
//!
//! A project is **not** a Rust crate and **not** a Lean build script:
//! - every `.hthr` file under `[paths] src` (default `src/`) is checkable and
//!   importable with full cross-file order independence;
//! - `[targets.<name>]` declares zero, one, or many native outputs (ELFs or
//!   System V `.s` drop-ins with certificates);
//! - `[policy]` may tighten checks (`deny-axioms = true`) and may never weaken
//!   a verdict (`cache`, `accept-stale-images`, `only`, `z` are refused);
//! - `[package] heather` pins a Heather version or range, checked alongside
//!   any optional `heather-toolchain` file.
//!
//! Reuses `crate::config`'s zero-dependency TOML subset parser.

use std::path::{Path, PathBuf};

use crate::args::CliError;
use crate::config::{self, Value};
use crate::loader;
use crate::toolchain;

/// The manifest file name at a project root.
pub const FILE: &str = "heather.toml";

/// The kind of artifact a `[targets.<name>]` table emits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TargetKind {
    Elf,
    Asm,
}

impl TargetKind {
    pub fn as_str(self) -> &'static str {
        match self {
            TargetKind::Elf => "elf",
            TargetKind::Asm => "asm",
        }
    }
}

/// One declared output in `[targets.<name>]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Target {
    pub name: String,
    /// `<module>::<fn>` or `<file.hthr>::<fn>`.
    pub entry: String,
    pub kind: TargetKind,
    /// If true, deleting the entry function or module does not break
    /// `heather check` or default `heather build`.
    pub optional: bool,
    pub args: Vec<String>,
    pub stack: Option<String>,
    pub arena: Option<String>,
    pub certify: bool,
    /// Output path override (relative to project root if relative).
    pub out: Option<PathBuf>,
}

/// A parsed `heather.toml` project manifest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Project {
    pub root: PathBuf,
    pub file: PathBuf,
    pub name: String,
    pub version: String,
    pub heather: Option<String>,
    pub src: PathBuf,
    pub tests: Option<PathBuf>,
    pub extra_search: Vec<PathBuf>,
    pub deny_axioms: bool,
    pub targets: Vec<Target>,
}

impl Project {
    /// Module search roots for commands running inside this project:
    /// `src/` first, then any extra `[paths] search`, then the discovered
    /// Heather library roots (or workspace `[paths] search`).
    pub fn search_roots(&self, cwd: &Path, workspace: Option<&config::Workspace>) -> Vec<PathBuf> {
        let mut out = Vec::new();
        let mut push_unique = |p: PathBuf| {
            if p.is_dir() && !out.iter().any(|existing: &PathBuf| existing == &p) {
                out.push(p);
            }
        };
        push_unique(self.src.clone());
        for extra in &self.extra_search {
            push_unique(extra.clone());
        }
        for lib in config::default_search(cwd, workspace) {
            push_unique(lib);
        }
        out
    }

    pub fn target(&self, name: &str) -> Option<&Target> {
        self.targets.iter().find(|t| t.name == name)
    }

    /// Resolve a target's `entry` (`<module>::<fn>` or `<file.hthr>::<fn>`)
    /// to `(file_path, function_name)` if the file exists.
    pub fn resolve_entry(&self, target: &Target, search: &[PathBuf]) -> Result<(PathBuf, String), String> {
        if let Some(at) = target.entry.find(".hthr::") {
            let (rel_file, func) = (&target.entry[..at + ".hthr".len()], &target.entry[at + ".hthr::".len()..]);
            let file = if Path::new(rel_file).is_absolute() {
                PathBuf::from(rel_file)
            } else {
                self.root.join(rel_file)
            };
            if !file.is_file() {
                return Err(format!("no file `{}` for target `{}`", file.display(), target.name));
            }
            return Ok((file, func.to_string()));
        }
        let Some((module, func)) = target.entry.split_once("::") else {
            return Err(format!(
                "target `{}` entry `{}` must be `<module>::<fn>` or `<file.hthr>::<fn>`",
                target.name, target.entry
            ));
        };
        let file = loader::find_module(module, search)
            .map_err(|why| format!("target `{}` entry `{}`: {why}", target.name, target.entry))?;
        Ok((file, func.to_string()))
    }

    /// True if a target's entry module and top-level function declaration
    /// exist on disk. Used to skip deleted `optional = true` targets cleanly.
    pub fn entry_present(&self, target: &Target, search: &[PathBuf]) -> bool {
        let Ok((file, func)) = self.resolve_entry(target, search) else {
            return false;
        };
        let Ok(src) = std::fs::read_to_string(&file) else {
            return false;
        };
        let Ok(ast) = heather_syntax::parse_file(&src) else {
            // If the file exists but currently has a syntax error, treat the
            // target as present so the user sees the real compiler error.
            return true;
        };
        ast.items.iter().any(|item| match item {
            heather_syntax::ast::Item::Decl(d) => d.name == func,
            heather_syntax::ast::Item::Prefixed(p) => p.decl.name == func,
            _ => false,
        })
    }

    /// Active targets in declaration order: skips `optional = true` targets
    /// whose entry was deleted.
    pub fn active_targets(&self, search: &[PathBuf]) -> Vec<&Target> {
        self.targets
            .iter()
            .filter(|t| !t.optional || self.entry_present(t, search))
            .collect()
    }

    /// Default target for `heather run`: `main` if active, else the sole
    /// active ELF target.
    pub fn default_run_target(&self, search: &[PathBuf]) -> Option<&Target> {
        let active: Vec<&Target> = self.active_targets(search)
            .into_iter()
            .filter(|t| t.kind == TargetKind::Elf)
            .collect();
        active.iter().copied().find(|t| t.name == "main").or_else(|| {
            if active.len() == 1 {
                Some(active[0])
            } else {
                None
            }
        })
    }

    /// Check `heather.toml`'s `heather` pin and any `heather-toolchain` file
    /// above `cwd` against the running Heather version.
    pub fn check_pin(&self, cwd: &Path) -> Result<(), CliError> {
        let file_pin = toolchain::read_toolchain_file(cwd)?;
        toolchain::check_version_pin(
            self.heather.as_deref().map(|p| (self.file.as_path(), p)),
            file_pin.as_ref().map(|(f, p)| (f.as_path(), p.as_str())),
            toolchain::Version::current(),
        )
    }
}

/// Find the nearest `heather.toml` above `cwd`.
pub fn find(cwd: &Path) -> Option<PathBuf> {
    let start = if cwd.is_absolute() {
        cwd.to_path_buf()
    } else {
        std::env::current_dir().ok()?.join(cwd)
    };
    let mut dir = Some(start.as_path());
    while let Some(d) = dir {
        let file = d.join(FILE);
        if file.is_file() {
            return Some(file);
        }
        dir = d.parent();
    }
    None
}

/// Discover and parse the nearest `heather.toml` above `cwd`.
pub fn discover(cwd: &Path) -> Result<Option<Project>, CliError> {
    let Some(file) = find(cwd) else {
        return Ok(None);
    };
    let text = std::fs::read_to_string(&file)
        .map_err(|e| bad(&file, 0, format!("cannot read it: {e}")))?;
    let root = file.parent().map(Path::to_path_buf).unwrap_or_default();
    parse_manifest(&root, &file, &text).map(Some)
}

/// Non-failing helper for callers after the front door.
pub fn current(cwd: &Path) -> Option<Project> {
    discover(cwd).ok().flatten()
}

/// Check any toolchain pin active at `cwd` (from `heather.toml` and/or
/// `heather-toolchain`).
pub fn check_active_pin(cwd: &Path) -> Result<(), CliError> {
    let project = discover(cwd)?;
    let file_pin = toolchain::read_toolchain_file(cwd)?;
    toolchain::check_version_pin(
        project.as_ref().and_then(|p| p.heather.as_deref().map(|v| (p.file.as_path(), v))),
        file_pin.as_ref().map(|(f, p)| (f.as_path(), p.as_str())),
        toolchain::Version::current(),
    )
}

/// Keys that may never appear in `heather.toml` because they weaken or alter
/// what a verdict means.
const COMMAND_LINE_ONLY: &[(&str, &str)] = &[
    ("cache", "`--cache`"),
    ("accept-stale-images", "`--accept-stale-images`"),
    ("images", "`--accept-stale-images`"),
    ("only", "`--only`"),
    ("review", "`--review`"),
    ("meaning-check", "`--meaning-check`"),
    ("expectations", "`--expectations`"),
    ("z", "`-Z`"),
];

pub fn parse_manifest(root: &Path, file: &Path, text: &str) -> Result<Project, CliError> {
    let doc = config::parse(text).map_err(|(line, msg)| bad(file, line, msg))?;
    let mut name: Option<String> = None;
    let mut version = String::from("0.1.0");
    let mut heather: Option<String> = None;
    let mut src = root.join("src");
    let mut tests: Option<PathBuf> = None;
    let mut extra_search = Vec::new();
    let mut deny_axioms = false;
    let mut targets = Vec::new();

    for (table, entries) in &doc {
        let first_line = entries.values().map(|(l, _)| *l).min().unwrap_or(0);
        match table.as_str() {
            "" => {
                if let Some((key, (line, _))) = entries.iter().next() {
                    return Err(bad(
                        file,
                        *line,
                        format!("`{key}` is outside any table; tables are `[package]`, `[paths]`, `[policy]`, and `[targets.<name>]`"),
                    ));
                }
            }
            "package" => {
                for (key, (line, value)) in entries {
                    match (key.as_str(), value) {
                        ("name", Value::Str(s)) if !s.trim().is_empty() => name = Some(s.trim().to_string()),
                        ("name", _) => return Err(bad(file, *line, "`name` must be a non-empty string".into())),
                        ("version", Value::Str(s)) if !s.trim().is_empty() => version = s.trim().to_string(),
                        ("version", _) => return Err(bad(file, *line, "`version` must be a non-empty string".into())),
                        ("heather", Value::Str(s)) => {
                            toolchain::VersionReq::parse(s).map_err(|msg| bad(file, *line, msg))?;
                            heather = Some(s.trim().to_string());
                        }
                        ("heather", _) => return Err(bad(file, *line, "`heather` must be a version or range string (e.g. \"0.1.0\" or \"^0.1\")".into())),
                        _ => return Err(unknown_key(file, *line, "package", key, &["name", "version", "heather"])),
                    }
                }
            }
            "paths" => {
                for (key, (line, value)) in entries {
                    match (key.as_str(), value) {
                        ("src", Value::Str(s)) => src = toolchain::resolve_in(root, Path::new(s)),
                        ("src", _) => return Err(bad(file, *line, "`src` must be a directory path string".into())),
                        ("tests", Value::Str(s)) => tests = Some(toolchain::resolve_in(root, Path::new(s))),
                        ("tests", _) => return Err(bad(file, *line, "`tests` must be a directory path string".into())),
                        ("search", Value::Array(items)) => {
                            for item in items {
                                let Value::Str(s) = item else {
                                    return Err(bad(file, *line, "`search` must be a list of directory strings".into()));
                                };
                                extra_search.push(toolchain::resolve_in(root, Path::new(s)));
                            }
                        }
                        ("search", _) => return Err(bad(file, *line, "`search` must be a list of directory strings".into())),
                        _ => return Err(unknown_key(file, *line, "paths", key, &["src", "tests", "search"])),
                    }
                }
            }
            "policy" => {
                for (key, (line, value)) in entries {
                    match (key.as_str(), value) {
                        ("deny-axioms", Value::Bool(b)) => deny_axioms = *b,
                        ("deny-axioms", _) => return Err(bad(file, *line, "`deny-axioms` must be `true` or `false`".into())),
                        _ => {
                            if let Some((_, flag)) = COMMAND_LINE_ONLY.iter().find(|(k, _)| k == key) {
                                return Err(bad(
                                    file,
                                    *line,
                                    format!("`{key}` weakens or alters a verdict, so it belongs on the command line ({flag}), not in `heather.toml`"),
                                ));
                            }
                            return Err(unknown_key(file, *line, "policy", key, &["deny-axioms"]));
                        }
                    }
                }
            }
            t => {
                if let Some(tname) = t.strip_prefix("targets.") {
                    if tname.is_empty() || tname.contains('.') {
                        return Err(bad(file, first_line, format!("invalid target table `[{t}]`: expected `[targets.<name>]`")));
                    }
                    let mut entry: Option<String> = None;
                    let mut kind = TargetKind::Elf;
                    let mut optional = false;
                    let mut args = Vec::new();
                    let mut stack = None;
                    let mut arena = None;
                    let mut certify = true;
                    let mut out = None;
                    for (key, (line, value)) in entries {
                        match (key.as_str(), value) {
                            ("entry", Value::Str(s)) if !s.trim().is_empty() => entry = Some(s.trim().to_string()),
                            ("entry", _) => return Err(bad(file, *line, "`entry` must be a string like `\"main::main\"`".into())),
                            ("kind", Value::Str(s)) if s == "elf" => kind = TargetKind::Elf,
                            ("kind", Value::Str(s)) if s == "asm" => kind = TargetKind::Asm,
                            ("kind", _) => return Err(bad(file, *line, "`kind` must be `\"elf\"` or `\"asm\"`".into())),
                            ("optional", Value::Bool(b)) => optional = *b,
                            ("optional", _) => return Err(bad(file, *line, "`optional` must be `true` or `false`".into())),
                            ("args", Value::Array(items)) => {
                                for item in items {
                                    let Value::Str(s) = item else {
                                        return Err(bad(file, *line, "`args` must be a list of strings".into()));
                                    };
                                    args.push(s.clone());
                                }
                            }
                            ("args", _) => return Err(bad(file, *line, "`args` must be a list of strings".into())),
                            ("stack", Value::Str(s)) => {
                                config::parse_size(s).map_err(|m| bad(file, *line, m))?;
                                stack = Some(s.clone());
                            }
                            ("stack", _) => return Err(bad(file, *line, "`stack` must be a size string like `\"1MiB\"`".into())),
                            ("arena", Value::Str(s)) => {
                                config::parse_size(s).map_err(|m| bad(file, *line, m))?;
                                arena = Some(s.clone());
                            }
                            ("arena", _) => return Err(bad(file, *line, "`arena` must be a size string like `\"16MiB\"`".into())),
                            ("certify", Value::Bool(b)) => certify = *b,
                            ("certify", _) => return Err(bad(file, *line, "`certify` must be `true` or `false`".into())),
                            ("out", Value::Str(s)) => out = Some(toolchain::resolve_in(root, Path::new(s))),
                            ("out", _) => return Err(bad(file, *line, "`out` must be a path string".into())),
                            _ => {
                                return Err(unknown_key(
                                    file,
                                    *line,
                                    t,
                                    key,
                                    &["entry", "kind", "optional", "args", "stack", "arena", "certify", "out"],
                                ));
                            }
                        }
                    }
                    let Some(entry) = entry else {
                        return Err(bad(file, first_line, format!("target `{tname}` needs `entry = \"module::fn\"`")));
                    };
                    targets.push(Target {
                        name: tname.to_string(),
                        entry,
                        kind,
                        optional,
                        args,
                        stack,
                        arena,
                        certify,
                        out,
                    });
                } else {
                    return Err(bad(
                        file,
                        first_line,
                        format!("unknown table `[{t}]`; tables are `[package]`, `[paths]`, `[policy]`, and `[targets.<name>]`"),
                    ));
                }
            }
        }
    }

    let Some(name) = name else {
        return Err(bad(file, 0, "`heather.toml` needs `[package]` with `name = \"...\"`".into()));
    };
    if tests.is_none() && root.join("tests").is_dir() {
        tests = Some(root.join("tests"));
    }

    Ok(Project {
        root: root.to_path_buf(),
        file: file.to_path_buf(),
        name,
        version,
        heather,
        src,
        tests,
        extra_search,
        deny_axioms,
        targets,
    })
}

fn bad(file: &Path, line: usize, message: String) -> CliError {
    let place = if line > 0 { format!("{}:{line}", file.display()) } else { file.display().to_string() };
    let mut err = CliError::new("cli/bad-config", format!("{place}: {message}"));
    err.notes.push("docs/infrastructure/projects-and-packaging-design.md §5 describes `heather.toml`".into());
    err
}

fn unknown_key(file: &Path, line: usize, table: &str, key: &str, known: &[&str]) -> CliError {
    let mut err = bad(
        file,
        line,
        format!("`[{table}]` has no `{key}`; it takes {}", known.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", ")),
    );
    if let Some(near) = crate::args::nearest(key, known.iter().copied()) {
        err.helps.push(format!("did you mean `{near}`?"));
    }
    err
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load(text: &str) -> Result<Project, CliError> {
        parse_manifest(Path::new("/p"), Path::new("/p/heather.toml"), text)
    }

    #[test]
    fn parses_hybrid_and_multi_target_manifest() {
        let p = load(
            "[package]\nname = \"codec\"\nversion = \"0.2.0\"\nheather = \"^0.1.0\"\n\n\
             [paths]\nsrc = \"src\"\n\n\
             [policy]\ndeny-axioms = true\n\n\
             [targets.main]\nentry = \"main::main\"\nkind = \"elf\"\noptional = true\n\n\
             [targets.crc]\nentry = \"crc::crc32\"\nkind = \"asm\"\nargs = [\"zeros:256\"]\nstack = \"1MiB\"\narena = \"4MiB\"\n",
        )
        .unwrap();
        assert_eq!(p.name, "codec");
        assert_eq!(p.version, "0.2.0");
        assert_eq!(p.heather.as_deref(), Some("^0.1.0"));
        assert_eq!(p.src, PathBuf::from("/p/src"));
        assert!(p.deny_axioms);
        assert_eq!(p.targets.len(), 2);
        let main = p.target("main").unwrap();
        assert!(main.optional);
        let crc = p.target("crc").unwrap();
        assert_eq!(crc.kind, TargetKind::Asm);
        assert_eq!(crc.args, vec!["zeros:256"]);
    }

    #[test]
    fn refuses_verdict_weakening_policy_and_missing_package_name() {
        assert!(load("[package]\nname = \"x\"\n[policy]\ncache = true\n").is_err());
        assert!(load("[package]\nname = \"x\"\n[policy]\naccept-stale-images = true\n").is_err());
        assert!(load("[package]\nversion = \"0.1.0\"\n").is_err());
        assert!(load("[package]\nname = \"x\"\nheather = \"bad..ver\"\n").is_err());
        let typo = load("[package]\nname = \"x\"\n[targets.a]\nentry = \"m::f\"\nkin = \"asm\"\n").unwrap_err();
        assert_eq!(typo.helps, vec!["did you mean `kind`?".to_string()]);
    }
}
