//! `.heather/config.toml`: the workspace's settings
//! (docs/infrastructure/cli-design.md §5.1).
//!
//! A **workspace** is the directory holding the nearest
//! `.heather/config.toml` above the working directory, found by walking up
//! as Cargo finds `.cargo/config.toml`. A bare `.heather/` is not one: the
//! declaration cache's default store is `.heather/cache` under whatever
//! directory a `--cache` run started in, so a directory a run once cached in
//! must not start meaning something else. The nearest file wins whole;
//! files further up are not merged into it, so what a run reads is one file
//! a person can open.
//!
//! What the file may say is deliberately small: where modules are searched
//! for, resource and presentation defaults, named profiles of presentation
//! and resource settings, and repository tasks (`[x]`, run by `heather x`
//! in a later phase; read and listed now). Nothing here can weaken a
//! verdict or select what a run means: a cache, stale images and `-Z`
//! switches stay on the command line, where a transcript shows them
//! (principle 2). Outside a workspace `heather` behaves as it always has.
//!
//! A user-level `~/.heather/config.toml` may set presentation only (the
//! default `--format`), and never makes a directory a workspace.
//!
//! The file is TOML, read by a reader of the subset these tables need
//! (tables, `key = value` with strings, integers, booleans, arrays and
//! inline tables, comments), because the crate takes no dependencies
//! (`issues/dependency-policy.md`). Anything the subset does not cover, and
//! any key the file has no use for, is refused with its line
//! (`error[cli/bad-config]`) rather than skipped: a setting that silently
//! does nothing is the failure this file exists to remove.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use crate::args::CliError;

/// The file's place under a workspace root.
pub const FILE: &str = ".heather/config.toml";

/// The profiles `-P` knows without a workspace (§4.3). They can not be
/// redefined: `-P inner` means the same in every checkout.
pub const BUILTIN_PROFILES: &[(&str, &[&str], &str)] = &[
    ("exact", &[], "the default: no cache, exact images (an unflagged run, the merge gate)"),
    ("cached", &["--cache"], "`--cache`: trust and record the declaration cache"),
    ("inner", &["--cache", "--accept-stale-images"], "`--cache --accept-stale-images`: the inner loop after editing the compiler"),
];

/// A workspace and what its file says.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Workspace {
    /// The directory holding `.heather/`.
    pub root: PathBuf,
    /// `root/.heather/config.toml`.
    pub file: PathBuf,
    /// `[paths] search`, each joined to `root`. `None` where the file does
    /// not say, and the search path is the one a run outside a workspace
    /// takes (`lib/std` and `lib` under the working directory).
    pub search: Option<Vec<PathBuf>>,
    pub defaults: Settings,
    pub profiles: Vec<Profile>,
    pub tasks: Vec<Task>,
    /// `[runs] keep`: how many run records to keep (`crate::runs`); 0
    /// records nothing.
    pub runs_keep: Option<usize>,
}

/// The settings a `[defaults]` table or a profile may give.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// A `--limits` spec (`dev`, `memory=8G,cpu=600`), as written.
    pub limits: Option<String>,
    pub kernel_workers: Option<usize>,
    /// `human`, `short` or `json`.
    pub format: Option<String>,
    /// `--max-output`: a size, as written (`16KiB`).
    pub max_output: Option<String>,
}

/// `[profile.<name>]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Profile {
    pub name: String,
    pub settings: Settings,
    pub about: Option<String>,
}

/// `[x] <name> = { run = "…", about = "…" }`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Task {
    pub name: String,
    pub run: String,
    pub about: Option<String>,
}

/// `~/.heather/config.toml`: presentation only.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct User {
    pub file: PathBuf,
    pub format: Option<String>,
}

/// The nearest workspace above `cwd`, read; `None` outside one.
pub fn discover(cwd: &Path) -> Result<Option<Workspace>, CliError> {
    let Some(file) = find(cwd) else { return Ok(None) };
    let text = std::fs::read_to_string(&file)
        .map_err(|e| bad(&file, 0, format!("cannot read it: {e}")))?;
    let root = file.parent().and_then(Path::parent).map(Path::to_path_buf).unwrap_or_default();
    read_workspace(&root, &file, &text).map(Some)
}

/// [`discover`], for a reader after the front door: the front door refuses
/// a run whose file does not read, so here an error is no workspace.
pub fn workspace(cwd: &Path) -> Option<Workspace> {
    discover(cwd).ok().flatten()
}

/// The search path a workspace gives `cwd`, if it gives one.
pub fn workspace_search(cwd: &Path) -> Option<Vec<PathBuf>> {
    workspace(cwd)?.search
}

/// The path of the nearest workspace file above `cwd`.
pub fn find(cwd: &Path) -> Option<PathBuf> {
    let start = if cwd.is_absolute() { cwd.to_path_buf() } else { std::env::current_dir().ok()?.join(cwd) };
    let home_file = user_file();
    let mut dir = Some(start.as_path());
    while let Some(d) = dir {
        let file = d.join(FILE);
        if file.is_file() && home_file.as_deref() != Some(file.as_path()) {
            return Some(file);
        }
        dir = d.parent();
    }
    None
}

/// `$HOME/.heather/config.toml`, where `HOME` is set.
pub fn user_file() -> Option<PathBuf> {
    let home = std::env::var_os("HOME").filter(|h| !h.is_empty())?;
    Some(PathBuf::from(home).join(FILE))
}

/// The user-level file, read; `None` where there is none.
pub fn user() -> Result<Option<User>, CliError> {
    let Some(file) = user_file().filter(|f| f.is_file()) else { return Ok(None) };
    let text = std::fs::read_to_string(&file).map_err(|e| bad(&file, 0, format!("cannot read it: {e}")))?;
    let doc = parse(&text).map_err(|(line, msg)| bad(&file, line, msg))?;
    let mut user = User { file: file.clone(), format: None };
    for (table, entries) in &doc {
        match table.as_str() {
            "" if entries.is_empty() => {}
            "defaults" => {
                for (key, (line, value)) in entries {
                    match key.as_str() {
                        "format" => user.format = Some(format_value(&file, *line, value)?),
                        _ => {
                            return Err(bad(&file, *line, format!(
                                "`{key}`: the user-level file sets presentation only (`format`); resources and paths belong to a workspace's `.heather/config.toml`"
                            )));
                        }
                    }
                }
            }
            other => {
                let line = entries.values().map(|(l, _)| *l).min().unwrap_or(0);
                return Err(bad(&file, line, format!("`[{other}]`: the user-level file has only `[defaults]` (presentation: `format`)")));
            }
        }
    }
    Ok(Some(user))
}

/// The profile `-P <name>` names: its flags for a command that takes
/// `takes(flag)`, and whether it weakens a verdict. A workspace profile's
/// settings apply where the command has the flag and are skipped where it
/// has not (`-P agent` on `fmt`), but a built-in's flags are the profile,
/// so a command without them refuses it.
pub fn profile_flags(
    name: &str,
    workspace: Option<&Workspace>,
    command: &str,
    takes: &dyn Fn(&str) -> bool,
) -> Result<Vec<String>, CliError> {
    if let Some((_, flags, _)) = BUILTIN_PROFILES.iter().find(|(n, _, _)| *n == name) {
        if let Some(missing) = flags.iter().find(|f| !takes(f)) {
            return Err(CliError::new(
                "cli/unknown-profile",
                format!("profile `{name}` sets `{missing}`, which `heather {command}` does not take"),
            ));
        }
        return Ok(flags.iter().map(|f| f.to_string()).collect());
    }
    let Some(profile) = workspace.and_then(|w| w.profiles.iter().find(|p| p.name == name)) else {
        let mut known: Vec<String> = BUILTIN_PROFILES.iter().map(|(n, _, _)| n.to_string()).collect();
        if let Some(w) = workspace {
            known.extend(w.profiles.iter().map(|p| p.name.clone()));
        }
        let mut err = CliError::new("cli/unknown-profile", format!("no profile `{name}`"));
        if let Some(near) = crate::args::nearest(name, known.iter().map(String::as_str)) {
            err.helps.push(format!("did you mean `-P {near}`?"));
        }
        err.notes.push(format!("profiles here: {}", known.join(", ")));
        err.notes.push("`heather help profiles` says what each means".into());
        return Err(err);
    };
    let mut out = Vec::new();
    let s = &profile.settings;
    if let Some(f) = &s.format
        && takes("--format")
    {
        out.extend(["--format".to_string(), f.clone()]);
    }
    if let Some(n) = s.kernel_workers
        && takes("--kernel-workers")
    {
        out.extend(["--kernel-workers".to_string(), n.to_string()]);
    }
    if let Some(m) = &s.max_output
        && takes("--max-output")
    {
        out.extend(["--max-output".to_string(), m.clone()]);
    }
    if let Some(l) = &s.limits {
        out.extend(["--limits".to_string(), l.clone()]);
    }
    Ok(out)
}

/// The search path of a run in `cwd` that names no `-L`: the workspace's
/// `[paths] search`, or else the discovered Heather library root
/// (`HEATHER_LIB_DIR` → `<exe>/../share/heather/lib` → sentinel-gated
/// `<cwd>/lib`), or else `lib/std` and `lib` under `cwd` where they exist.
pub fn default_search(cwd: &Path, workspace: Option<&Workspace>) -> Vec<PathBuf> {
    if let Some(dirs) = workspace.and_then(|w| w.search.clone()) {
        return dirs.into_iter().filter(|p| p.is_dir()).collect();
    }
    if let Some(found) = crate::toolchain::discover_lib_root(cwd, true) {
        let roots = crate::toolchain::lib_search_roots(&found.root);
        if !roots.is_empty() {
            return roots;
        }
    }
    ["lib/std", "lib"]
        .iter()
        .map(|dir| if cwd == Path::new(".") { PathBuf::from(dir) } else { cwd.join(dir) })
        .filter(|p| p.is_dir())
        .collect()
}

/// A whole number of bytes, or of KiB, MiB, GiB or TiB with `K`, `M`, `G`
/// or `T` (or `KiB`, `MiB`, …) after it: `--limits memory=8G`,
/// `--max-output 16KiB`.
pub fn parse_size(text: &str) -> Result<u64, String> {
    let bare = text.strip_suffix("iB").or_else(|| text.strip_suffix("ib")).unwrap_or(text);
    let (digits, shift) = match bare.as_bytes().last() {
        Some(b'K' | b'k') => (&bare[..bare.len() - 1], 10),
        Some(b'M' | b'm') => (&bare[..bare.len() - 1], 20),
        Some(b'G' | b'g') => (&bare[..bare.len() - 1], 30),
        Some(b'T' | b't') => (&bare[..bare.len() - 1], 40),
        _ if bare.len() == text.len() => (text, 0),
        _ => ("", 0),
    };
    let bad = || format!("`{text}` is not a size; a size is a number of bytes, or one with `K`, `M`, `G` or `T` after it");
    let n: u64 = digits.parse().map_err(|_| bad())?;
    n.checked_mul(1u64 << shift).ok_or_else(bad)
}

fn bad(file: &Path, line: usize, message: String) -> CliError {
    let place = if line > 0 { format!("{}:{line}", file.display()) } else { file.display().to_string() };
    let mut err = CliError::new("cli/bad-config", format!("{place}: {message}"));
    err.notes.push("docs/infrastructure/cli-design.md §5.1 lists what the file may say".into());
    err
}

fn read_workspace(root: &Path, file: &Path, text: &str) -> Result<Workspace, CliError> {
    let doc = parse(text).map_err(|(line, msg)| bad(file, line, msg))?;
    let mut ws = Workspace { root: root.to_path_buf(), file: file.to_path_buf(), ..Workspace::default() };
    for (table, entries) in &doc {
        let first_line = entries.values().map(|(l, _)| *l).min().unwrap_or(0);
        match table.as_str() {
            "" => {
                if let Some((key, (line, _))) = entries.iter().next() {
                    return Err(bad(file, *line, format!("`{key}` is outside any table; the tables are `[paths]`, `[defaults]`, `[profile.<name>]`, `[runs]` and `[x]`")));
                }
            }
            "paths" => {
                for (key, (line, value)) in entries {
                    match key.as_str() {
                        "search" => {
                            let Value::Array(items) = value else {
                                return Err(bad(file, *line, "`search` is a list of directories: `search = [\"lib/std\", \"lib\"]`".into()));
                            };
                            let mut dirs = Vec::new();
                            for item in items {
                                let Value::Str(s) = item else {
                                    return Err(bad(file, *line, "`search` is a list of directories (strings)".into()));
                                };
                                let p = PathBuf::from(s);
                                dirs.push(if p.is_absolute() { p } else { root.join(p) });
                            }
                            ws.search = Some(dirs);
                        }
                        _ => return Err(unknown_key(file, *line, "paths", key, &["search"])),
                    }
                }
            }
            "defaults" => ws.defaults = settings(file, "defaults", entries, false)?.0,
            "runs" => {
                for (key, (line, value)) in entries {
                    match (key.as_str(), value) {
                        ("keep", Value::Int(n)) if *n >= 0 => ws.runs_keep = Some(*n as usize),
                        ("keep", _) => return Err(bad(file, *line, "`keep` is how many run records to keep: 0 or more".into())),
                        _ => return Err(unknown_key(file, *line, "runs", key, &["keep"])),
                    }
                }
            }
            "x" => {
                for (name, (line, value)) in entries {
                    let task = match value {
                        Value::Str(run) => Task { name: name.clone(), run: run.clone(), about: None },
                        Value::Table(fields) => {
                            let mut run = None;
                            let mut about = None;
                            for (k, v) in fields {
                                match (k.as_str(), v) {
                                    ("run", Value::Str(s)) => run = Some(s.clone()),
                                    ("about", Value::Str(s)) => about = Some(s.clone()),
                                    _ => return Err(unknown_key(file, *line, &format!("x.{name}"), k, &["run", "about"])),
                                }
                            }
                            let Some(run) = run else {
                                return Err(bad(file, *line, format!("task `{name}` needs `run = \"…\"`")));
                            };
                            Task { name: name.clone(), run, about }
                        }
                        _ => return Err(bad(file, *line, format!("task `{name}` is `{{ run = \"…\", about = \"…\" }}`"))),
                    };
                    ws.tasks.push(task);
                }
            }
            t => match t.strip_prefix("profile.") {
                Some(name) if !name.is_empty() && !name.contains('.') => {
                    if BUILTIN_PROFILES.iter().any(|(n, _, _)| *n == name) {
                        return Err(bad(file, first_line, format!("`{name}` is a built-in profile and means the same everywhere; name this one differently")));
                    }
                    let (settings, about) = settings(file, t, entries, true)?;
                    ws.profiles.push(Profile { name: name.to_string(), settings, about });
                }
                _ => {
                    return Err(bad(file, first_line, format!("no table `[{t}]`; the tables are `[paths]`, `[defaults]`, `[profile.<name>]`, `[runs]` and `[x]`")));
                }
            },
        }
    }
    Ok(ws)
}

/// What weakens a verdict or selects its meaning, named so that a file
/// trying to set one is told where it goes instead.
const COMMAND_LINE_ONLY: &[(&str, &str)] = &[
    ("cache", "`--cache` (or `-P cached`)"),
    ("cache-dir", "`--cache-dir`"),
    ("accept-stale-images", "`--accept-stale-images` (or `-P inner`)"),
    ("images", "`--accept-stale-images` (or `-P inner`)"),
    ("only", "`--only`"),
    ("deny-axioms", "`--deny-axioms`"),
    ("review", "`--review`"),
    ("meaning-check", "`--meaning-check`"),
    ("expectations", "`--expectations`"),
    ("z", "`-Z`"),
];

fn settings(
    file: &Path,
    table: &str,
    entries: &BTreeMap<String, (usize, Value)>,
    profile: bool,
) -> Result<(Settings, Option<String>), CliError> {
    let mut s = Settings::default();
    let mut about = None;
    for (key, (line, value)) in entries {
        match key.as_str() {
            "limits" => match value {
                Value::Str(spec) => s.limits = Some(spec.clone()),
                _ => return Err(bad(file, *line, "`limits` is a `--limits` spec in quotes: `limits = \"dev\"`".into())),
            },
            "kernel-workers" => match value {
                Value::Int(n) if *n > 0 => s.kernel_workers = Some(*n as usize),
                _ => return Err(bad(file, *line, "`kernel-workers` is a positive integer".into())),
            },
            "format" => s.format = Some(format_value(file, *line, value)?),
            "about" if profile => match value {
                Value::Str(text) => about = Some(text.clone()),
                _ => return Err(bad(file, *line, "`about` is a string".into())),
            },
            "max-output" => match value {
                Value::Str(size) if parse_size(size).is_ok() => s.max_output = Some(size.clone()),
                Value::Int(n) if *n >= 0 => s.max_output = Some(n.to_string()),
                _ => return Err(bad(file, *line, "`max-output` is a size: `max-output = \"16KiB\"`".into())),
            },
            _ => {
                if let Some((_, flag)) = COMMAND_LINE_ONLY.iter().find(|(k, _)| k == key) {
                    let what = if profile { "a workspace profile" } else { "`[defaults]`" };
                    return Err(bad(file, *line, format!(
                        "`{key}` changes what a verdict means, so it is given on the command line ({flag}), never by {what}"
                    )));
                }
                let known: &[&str] = if profile {
                    &["format", "kernel-workers", "limits", "max-output", "about"]
                } else {
                    &["format", "kernel-workers", "limits", "max-output"]
                };
                return Err(unknown_key(file, *line, table, key, known));
            }
        }
    }
    Ok((s, about))
}

fn format_value(file: &Path, line: usize, value: &Value) -> Result<String, CliError> {
    match value {
        Value::Str(f) if matches!(f.as_str(), "human" | "short" | "json") => Ok(f.clone()),
        _ => Err(bad(file, line, "`format` is `\"human\"`, `\"short\"` or `\"json\"`".into())),
    }
}

fn unknown_key(file: &Path, line: usize, table: &str, key: &str, known: &[&str]) -> CliError {
    let mut err = bad(file, line, format!("`[{table}]` has no `{key}`; it takes {}", known.iter().map(|k| format!("`{k}`")).collect::<Vec<_>>().join(", ")));
    if let Some(near) = crate::args::nearest(key, known.iter().copied()) {
        err.helps.push(format!("did you mean `{near}`?"));
    }
    err
}

// ---------------------------------------------------------------------------
// The TOML subset.
// ---------------------------------------------------------------------------

/// A value of the subset.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Str(String),
    Int(i64),
    Bool(bool),
    Array(Vec<Value>),
    Table(Vec<(String, Value)>),
}

/// Each table's entries (the top level is `""`), with the line each was on.
pub type Document = BTreeMap<String, BTreeMap<String, (usize, Value)>>;

/// Reads the subset: `[a.b]` headers, `key = value` lines (a value may run
/// over lines while a bracket is open), `#` comments.
pub fn parse(text: &str) -> Result<Document, (usize, String)> {
    let mut doc: Document = BTreeMap::new();
    doc.insert(String::new(), BTreeMap::new());
    let mut table = String::new();
    let lines: Vec<&str> = text.lines().collect();
    let mut i = 0;
    while i < lines.len() {
        let number = i + 1;
        let mut line = strip_comment(lines[i]).trim().to_string();
        i += 1;
        if line.is_empty() {
            continue;
        }
        if let Some(header) = line.strip_prefix('[') {
            if header.starts_with('[') {
                return Err((number, "arrays of tables (`[[…]]`) are not part of this file".into()));
            }
            let Some(name) = header.strip_suffix(']') else {
                return Err((number, "a table header is `[name]`".into()));
            };
            let parts = name.split('.').map(|p| key_text(p.trim())).collect::<Result<Vec<_>, _>>().map_err(|m| (number, m))?;
            table = parts.join(".");
            if doc.contains_key(&table) {
                return Err((number, format!("`[{table}]` appears twice")));
            }
            doc.insert(table.clone(), BTreeMap::new());
            continue;
        }
        // A value whose brackets are still open goes on to the next lines.
        while depth(&line) > 0 && i < lines.len() {
            line.push(' ');
            line.push_str(strip_comment(lines[i]).trim());
            i += 1;
        }
        let Some((key, value)) = split_assignment(&line) else {
            return Err((number, format!("expected `key = value`, found `{line}`")));
        };
        let key = key_text(key.trim()).map_err(|m| (number, m))?;
        let mut cursor = Cursor { text: value.trim(), at: 0 };
        let value = cursor.value().map_err(|m| (number, m))?;
        cursor.skip_space();
        if cursor.at != cursor.text.len() {
            return Err((number, format!("unexpected `{}` after the value", &cursor.text[cursor.at..])));
        }
        let entries = doc.get_mut(&table).expect("inserted with its header");
        if entries.insert(key.clone(), (number, value)).is_some() {
            return Err((number, format!("`{key}` is set twice")));
        }
    }
    Ok(doc)
}

/// The line up to a `#` that is not inside a string.
fn strip_comment(line: &str) -> &str {
    let mut quote: Option<char> = None;
    let mut escaped = false;
    for (i, c) in line.char_indices() {
        match quote {
            Some('"') if escaped => escaped = false,
            Some('"') if c == '\\' => escaped = true,
            Some(q) if c == q => quote = None,
            Some(_) => {}
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '#' => return &line[..i],
            None => {}
        }
    }
    line
}

/// How many `[`/`{` are open at the end of `text`, outside strings.
fn depth(text: &str) -> i32 {
    let mut d = 0;
    let mut quote: Option<char> = None;
    let mut escaped = false;
    for c in text.chars() {
        match quote {
            Some('"') if escaped => escaped = false,
            Some('"') if c == '\\' => escaped = true,
            Some(q) if c == q => quote = None,
            Some(_) => {}
            None => match c {
                '"' | '\'' => quote = Some(c),
                '[' | '{' => d += 1,
                ']' | '}' => d -= 1,
                _ => {}
            },
        }
    }
    d
}

/// `key = value` at the first `=` outside a quoted key.
fn split_assignment(line: &str) -> Option<(&str, &str)> {
    let mut quote: Option<char> = None;
    for (i, c) in line.char_indices() {
        match quote {
            Some(q) if c == q => quote = None,
            Some(_) => {}
            None if c == '"' || c == '\'' => quote = Some(c),
            None if c == '=' => return Some((&line[..i], &line[i + 1..])),
            None => {}
        }
    }
    None
}

/// A bare key (`A-Za-z0-9_-`) or a quoted one.
fn key_text(key: &str) -> Result<String, String> {
    if key.len() >= 2 && ((key.starts_with('"') && key.ends_with('"')) || (key.starts_with('\'') && key.ends_with('\''))) {
        let mut cursor = Cursor { text: key, at: 0 };
        return match cursor.value()? {
            Value::Str(s) => Ok(s),
            _ => unreachable!("a quoted key reads as a string"),
        };
    }
    if key.is_empty() || !key.chars().all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-') {
        return Err(format!("`{key}` is not a key: a bare key is letters, digits, `-` and `_`; quote any other"));
    }
    Ok(key.to_string())
}

struct Cursor<'a> {
    text: &'a str,
    at: usize,
}

impl Cursor<'_> {
    fn peek(&self) -> Option<char> {
        self.text[self.at..].chars().next()
    }

    fn skip_space(&mut self) {
        while let Some(c) = self.peek()
            && c.is_whitespace()
        {
            self.at += c.len_utf8();
        }
    }

    fn eat(&mut self, c: char) -> bool {
        self.skip_space();
        if self.peek() == Some(c) {
            self.at += c.len_utf8();
            true
        } else {
            false
        }
    }

    fn value(&mut self) -> Result<Value, String> {
        self.skip_space();
        match self.peek() {
            Some('"') => self.basic_string().map(Value::Str),
            Some('\'') => self.literal_string().map(Value::Str),
            Some('[') => {
                self.at += 1;
                let mut items = Vec::new();
                loop {
                    if self.eat(']') {
                        return Ok(Value::Array(items));
                    }
                    items.push(self.value()?);
                    if !self.eat(',') {
                        if self.eat(']') {
                            return Ok(Value::Array(items));
                        }
                        return Err("an array's items are separated by `,` and it ends with `]`".into());
                    }
                }
            }
            Some('{') => {
                self.at += 1;
                let mut fields = Vec::new();
                if self.eat('}') {
                    return Ok(Value::Table(fields));
                }
                loop {
                    self.skip_space();
                    let start = self.at;
                    let rest = &self.text[start..];
                    let Some((key, _)) = split_assignment(rest) else {
                        return Err("an inline table is `{ key = value, … }`".into());
                    };
                    let key = key_text(key.trim())?;
                    self.at = start + rest.find('=').expect("split at an `=`") + 1;
                    if fields.iter().any(|(k, _)| *k == key) {
                        return Err(format!("`{key}` is set twice"));
                    }
                    let v = self.value()?;
                    fields.push((key, v));
                    if self.eat('}') {
                        return Ok(Value::Table(fields));
                    }
                    if !self.eat(',') {
                        return Err("an inline table's fields are separated by `,` and it ends with `}`".into());
                    }
                }
            }
            Some(_) => {
                let rest = &self.text[self.at..];
                let end = rest.find(|c: char| c == ',' || c == ']' || c == '}' || c.is_whitespace()).unwrap_or(rest.len());
                let word = &rest[..end];
                self.at += end;
                match word {
                    "true" => Ok(Value::Bool(true)),
                    "false" => Ok(Value::Bool(false)),
                    _ => word
                        .replace('_', "")
                        .parse::<i64>()
                        .map(Value::Int)
                        .map_err(|_| format!("`{word}` is not a value here: a string is quoted (`\"{word}\"`)")),
                }
            }
            None => Err("a value is missing after `=`".into()),
        }
    }

    fn basic_string(&mut self) -> Result<String, String> {
        if self.text[self.at..].starts_with("\"\"\"") {
            return Err("multi-line strings are not part of this file".into());
        }
        self.at += 1;
        let mut out = String::new();
        let mut chars = self.text[self.at..].char_indices();
        while let Some((i, c)) = chars.next() {
            match c {
                '"' => {
                    self.at += i + 1;
                    return Ok(out);
                }
                '\\' => match chars.next() {
                    Some((_, '"')) => out.push('"'),
                    Some((_, '\\')) => out.push('\\'),
                    Some((_, 'n')) => out.push('\n'),
                    Some((_, 't')) => out.push('\t'),
                    Some((_, other)) => return Err(format!("`\\{other}` is not an escape this file reads")),
                    None => break,
                },
                c => out.push(c),
            }
        }
        Err("a string is not closed".into())
    }

    fn literal_string(&mut self) -> Result<String, String> {
        self.at += 1;
        let rest = &self.text[self.at..];
        let Some(end) = rest.find('\'') else { return Err("a string is not closed".into()) };
        self.at += end + 1;
        Ok(rest[..end].to_string())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_subset_reads_tables_values_and_comments() {
        let doc = parse(
            "# top\n[paths]\nsearch = [\"lib/std\", 'lib'] # trailing\n\n[defaults]\nlimits = \"dev\"\nkernel-workers = 8\n\
             [profile.agent]\nformat = \"short\"\n[x]\ntest = { run = \"scripts/test\", about = \"a # in a string\" }\n\
             many = [\n  \"a\",\n  \"b\",\n]\n",
        )
        .unwrap();
        assert_eq!(doc["paths"]["search"].1, Value::Array(vec![Value::Str("lib/std".into()), Value::Str("lib".into())]));
        assert_eq!(doc["defaults"]["kernel-workers"], (7, Value::Int(8)));
        assert_eq!(
            doc["x"]["test"].1,
            Value::Table(vec![("run".into(), Value::Str("scripts/test".into())), ("about".into(), Value::Str("a # in a string".into()))])
        );
        assert_eq!(doc["x"]["many"].1, Value::Array(vec![Value::Str("a".into()), Value::Str("b".into())]));
        assert!(doc.contains_key("profile.agent"));
    }

    #[test]
    fn the_subset_refuses_with_a_line() {
        assert_eq!(parse("[a]\nx = 1\nx = 2\n").unwrap_err().0, 3);
        assert_eq!(parse("x = dev\n").unwrap_err(), (1, "`dev` is not a value here: a string is quoted (`\"dev\"`)".into()));
        assert_eq!(parse("[a]\n[a]\n").unwrap_err().0, 2);
        assert!(parse("[[a]]\n").is_err());
        assert!(parse("x = \"open\n").is_err());
        assert!(parse("just words\n").is_err());
    }

    fn ws(text: &str) -> Result<Workspace, CliError> {
        read_workspace(Path::new("/w"), Path::new("/w/.heather/config.toml"), text)
    }

    #[test]
    fn a_workspace_file_is_read_and_checked() {
        let w = ws("[paths]\nsearch = [\"lib/std\", \"/abs\"]\n[defaults]\nlimits = \"dev\"\nkernel-workers = 4\n\
                    [profile.agent]\nformat = \"short\"\nabout = \"for agents\"\n[x]\nissue = \"scripts/issue\"\n")
        .unwrap();
        assert_eq!(w.search, Some(vec![PathBuf::from("/w/lib/std"), PathBuf::from("/abs")]));
        assert_eq!(w.defaults, Settings { limits: Some("dev".into()), kernel_workers: Some(4), format: None, max_output: None });
        assert_eq!(w.profiles[0].name, "agent");
        assert_eq!(w.profiles[0].settings.format.as_deref(), Some("short"));
        assert_eq!(w.tasks, vec![Task { name: "issue".into(), run: "scripts/issue".into(), about: None }]);
    }

    #[test]
    fn a_workspace_file_cannot_weaken_a_verdict() {
        for text in ["[defaults]\ncache = true\n", "[profile.fast]\naccept-stale-images = true\n", "[defaults]\nonly = \"x\"\n"] {
            let err = ws(text).unwrap_err();
            assert_eq!(err.code, "cli/bad-config");
            assert!(err.message.contains("on the command line"), "{text}: {}", err.message);
        }
        assert!(ws("[profile.inner]\nformat = \"short\"\n").unwrap_err().message.contains("built-in profile"));
        let typo = ws("[defaults]\nkernel-worker = 2\n").unwrap_err();
        assert_eq!(typo.helps, vec!["did you mean `kernel-workers`?".to_string()]);
        assert!(ws("[default]\n").unwrap_err().message.contains("no table `[default]`"));
        assert!(ws("[defaults]\nformat = \"fancy\"\n").is_err());
    }

    #[test]
    fn profiles_expand_to_flags() {
        let w = ws("[profile.agent]\nformat = \"short\"\nkernel-workers = 2\n").unwrap();
        let all = |_: &str| true;
        let no_format = |f: &str| f != "--format";
        assert_eq!(profile_flags("inner", None, "check", &all).unwrap(), vec!["--cache", "--accept-stale-images"]);
        assert_eq!(profile_flags("exact", None, "check", &all).unwrap(), Vec::<String>::new());
        assert_eq!(profile_flags("agent", Some(&w), "check", &all).unwrap(), vec!["--format", "short", "--kernel-workers", "2"]);
        assert_eq!(profile_flags("agent", Some(&w), "eval", &no_format).unwrap(), vec!["--kernel-workers", "2"]);
        let refused = profile_flags("cached", None, "fmt", &|_| false).unwrap_err();
        assert!(refused.message.contains("`--cache`, which `heather fmt` does not take"));
        let unknown = profile_flags("innr", Some(&w), "check", &all).unwrap_err();
        assert_eq!(unknown.code, "cli/unknown-profile");
        assert_eq!(unknown.helps, vec!["did you mean `-P inner`?".to_string()]);
    }
}
