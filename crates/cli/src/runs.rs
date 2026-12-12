//! Run records (docs/infrastructure/cli-design.md §6.5): every `check` run
//! inside a workspace keeps what it reported, unbounded, under
//! `<workspace>/target/heather/runs/<id>/`:
//!
//! - `cmd.json`: the command line (`argv`, as run, and `typed`, as typed
//!   before the front door expanded it), the working directory, when it started,
//!   its process id, the settings it ran under (`heather env`'s rows) and
//!   the `--timings` table it wrote, if it wrote one;
//! - `events.jsonl`: the whole event stream (`report.rs`), whatever
//!   `--format` and `--max-output` printed;
//! - `end.json`: the exit code and when the run ended. A record without one
//!   was stopped from outside (a `SIGKILL`) before it could say so.
//!
//! `heather show run:last` prints a record again, in any format, and
//! `heather check @failed` reads the last one's refusals. An expensive fact
//! is computed once and fetched as often as needed: an agent that saw a
//! diagnostic cut by `--max-output` asks for it, not for the run again.
//!
//! Records are per worktree, under `target/` (never under
//! `HEATHER_CACHE_DIR`, which worktrees share), and the newest `keep` are
//! kept: `[runs] keep = <n>` in `.heather/config.toml` (20 by default; 0
//! records nothing), or `HEATHER_RUNS=off`. Outside a workspace nothing is
//! recorded, as nothing else of the workspace machinery applies there.
//! Writing a record is best effort: a record that cannot be written costs
//! the run nothing but the record.

use std::io::Write;
use std::path::{Path, PathBuf};

use crate::args::json;
use crate::config;

/// Where records go below a workspace root.
pub const DIR: &str = "target/heather/runs";

/// How many records a workspace keeps unless its file says otherwise.
pub const KEEP: usize = 20;

/// The runs directory for `cwd`, and how many records to keep there; `None`
/// outside a workspace, or where recording is off.
pub fn place(cwd: &Path) -> Option<(PathBuf, usize)> {
    if std::env::var("HEATHER_RUNS").is_ok_and(|v| v == "off" || v == "0") {
        return None;
    }
    let ws = config::workspace(cwd)?;
    let keep = ws.runs_keep.unwrap_or(KEEP);
    if keep == 0 {
        return None;
    }
    Some((ws.root.join(DIR), keep))
}

/// The command line as it was typed, before the front door expanded it
/// (`args::front_door`): what a record shows a person. `argv` keeps the
/// expanded line the run executed, which `@failed` and `--plan` read.
static TYPED: std::sync::OnceLock<Vec<String>> = std::sync::OnceLock::new();

/// Says what was typed; the first call wins.
pub fn set_typed(argv: Vec<String>) {
    let _ = TYPED.set(argv);
}

/// One run's record, being written.
pub struct Record {
    pub id: String,
    pub dir: PathBuf,
    events: std::fs::File,
}

/// The CPU time, user and system, this process and the children it has
/// waited for have used, in milliseconds: what `check --plan` compares with
/// the CPU rail.
#[allow(unsafe_code)]
fn cpu_ms() -> u128 {
    let mut total = 0u128;
    for who in [libc::RUSAGE_SELF, libc::RUSAGE_CHILDREN] {
        // SAFETY: `getrusage` writes one `rusage` into the zeroed value it is
        // given and reads nothing else.
        let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
        if unsafe { libc::getrusage(who, &mut usage) } == 0 {
            for t in [usage.ru_utime, usage.ru_stime] {
                total += t.tv_sec as u128 * 1000 + t.tv_usec as u128 / 1000;
            }
        }
    }
    total
}

fn now_ms() -> u128 {
    std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_millis())
}

impl Record {
    /// Starts a record for a run in `cwd` of `argv` (the command line after
    /// `heather`), with `settings` (a JSON array) and the `--timings` table
    /// it writes. `None` where nothing is recorded or the directory cannot
    /// be made.
    pub fn start(cwd: &Path, argv: &[String], settings: String, timings: Option<&Path>) -> Option<Record> {
        let (root, keep) = place(cwd)?;
        std::fs::create_dir_all(&root).ok()?;
        let started = now_ms();
        let pid = std::process::id();
        let mut salt = 0u32;
        let (id, dir) = loop {
            let seed = format!("{started}:{pid}:{salt}");
            let hash = heather_cache::sha256::sha256(seed.as_bytes());
            let id = format!("r-{:02x}{:02x}{:02x}", hash[0], hash[1], hash[2]);
            let dir = root.join(&id);
            match std::fs::create_dir(&dir) {
                Ok(()) => break (id, dir),
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists && salt < 8 => salt += 1,
                Err(_) => return None,
            }
        };
        let cwd_abs = if cwd.is_absolute() { cwd.to_path_buf() } else { std::env::current_dir().ok()?.join(cwd) };
        let cmd = json::object(&[
            ("schema", json::number(1)),
            ("id", json::string(&id)),
            ("argv", json::strings(argv.iter().map(String::as_str))),
            ("typed", TYPED.get().map_or_else(json::null, |t| json::strings(t.iter().map(String::as_str)))),
            ("command", json::string(argv.first().map_or("", String::as_str))),
            ("cwd", json::string(&cwd_abs.display().to_string())),
            ("started_ms", started.to_string()),
            ("pid", json::number(pid as usize)),
            ("settings", settings),
            ("timings", timings.map_or_else(json::null, |p| json::string(&cwd_abs.join(p).display().to_string()))),
        ]);
        std::fs::write(dir.join("cmd.json"), format!("{cmd}\n")).ok()?;
        let events = std::fs::File::create(dir.join("events.jsonl")).ok()?;
        prune(&root, keep, &id);
        Some(Record { id, dir, events })
    }

    /// The event stream's file.
    pub fn events(&mut self) -> &mut dyn Write {
        &mut self.events
    }

    /// Says how the run ended.
    pub fn finish(&mut self, exit: u8) {
        let _ = self.events.flush();
        finish_at(&self.dir, exit, None);
    }
}

/// Writes `end.json` into a record: the exit code, and for a run stopped at
/// a rail or by an interrupt, its code (`rail/cpu`).
pub fn finish_at(dir: &Path, exit: u8, code: Option<&str>) {
    let end = json::object(&[
        ("exit", json::number(exit as usize)),
        ("code", code.map_or_else(json::null, json::string)),
        ("finished_ms", now_ms().to_string()),
        ("cpu_ms", cpu_ms().to_string()),
    ]);
    let _ = std::fs::write(dir.join("end.json"), format!("{end}\n"));
}

/// Removes all but the newest `keep` records (never `current`).
fn prune(root: &Path, keep: usize, current: &str) {
    let all = list_in(root);
    if all.len() <= keep {
        return;
    }
    for old in &all[..all.len() - keep] {
        if old.id != current {
            let _ = std::fs::remove_dir_all(&old.dir);
        }
    }
}

/// A record as read back.
#[derive(Clone, Debug)]
pub struct Stored {
    pub id: String,
    pub dir: PathBuf,
    pub cmd: String,
    pub started_ms: u128,
    /// `end.json`, if the run wrote one.
    pub end: Option<String>,
}

impl Stored {
    /// A field of `cmd.json` (a string field's raw JSON text).
    pub fn cmd_field(&self, name: &str) -> Option<String> {
        field(&self.cmd, name)
    }

    /// The command line as typed, where the record kept it, else as run;
    /// each word unquoted.
    pub fn typed(&self) -> Vec<String> {
        self.cmd_field("typed").or_else(|| self.cmd_field("argv")).map(|a| elements(&a).iter().map(|w| unquote(w)).collect()).unwrap_or_default()
    }

    pub fn exit(&self) -> Option<u8> {
        self.end.as_ref().and_then(|e| field(e, "exit")).and_then(|v| v.parse().ok())
    }

    pub fn events(&self) -> String {
        std::fs::read_to_string(self.dir.join("events.jsonl")).unwrap_or_default()
    }

    /// How long the run took, from start to `end.json`.
    pub fn wall_ms(&self) -> Option<u128> {
        let finished: u128 = self.end.as_ref().and_then(|e| field(e, "finished_ms")).and_then(|v| v.parse().ok())?;
        Some(finished.saturating_sub(self.started_ms))
    }

    /// The CPU time the run used, where its record says (records before
    /// `cpu_ms` was written do not).
    pub fn cpu_ms(&self) -> Option<u128> {
        self.end.as_ref().and_then(|e| field(e, "cpu_ms")).and_then(|v| v.parse().ok())
    }

    /// The targets its verdicts named, in order.
    pub fn verdict_paths(&self) -> Vec<String> {
        self.events().lines().filter(|l| field(l, "event").as_deref() == Some("verdict")).filter_map(|l| field(l, "path")).collect()
    }
}

/// Every record under `root`, oldest first.
fn list_in(root: &Path) -> Vec<Stored> {
    let Ok(entries) = std::fs::read_dir(root) else { return Vec::new() };
    let mut out: Vec<Stored> = entries
        .flatten()
        .filter_map(|e| {
            let dir = e.path();
            let id = dir.file_name()?.to_str()?.to_string();
            if !id.starts_with("r-") {
                return None;
            }
            let cmd = std::fs::read_to_string(dir.join("cmd.json")).ok()?;
            let started_ms = field(&cmd, "started_ms").and_then(|v| v.parse().ok()).unwrap_or(0);
            let end = std::fs::read_to_string(dir.join("end.json")).ok();
            Some(Stored { id, dir, cmd, started_ms, end })
        })
        .collect();
    out.sort_by(|a, b| a.started_ms.cmp(&b.started_ms).then_with(|| a.id.cmp(&b.id)));
    out
}

/// Every record of the workspace above `cwd`, oldest first.
pub fn list(cwd: &Path) -> Result<Vec<Stored>, String> {
    let ws = config::workspace(cwd)
        .ok_or_else(|| format!("runs are recorded inside a workspace, and there is no {} above {}", config::FILE, cwd.display()))?;
    Ok(list_in(&ws.root.join(DIR)))
}

/// The record a reference names: `last`, `-2` (the one before last), or an
/// id or a prefix of one (`r-7f3a`, `7f3a`).
pub fn find(cwd: &Path, reference: &str) -> Result<Stored, String> {
    let all = list(cwd)?;
    if all.is_empty() {
        return Err("no run is recorded here yet".into());
    }
    let pick = match reference {
        "last" | "-1" => all.last().cloned(),
        r if r.starts_with('-') => {
            let back: usize = r[1..].parse().map_err(|_| format!("`run:{r}` is not a run: `run:last`, `run:-2` or an id"))?;
            all.len().checked_sub(back).and_then(|i| all.get(i).cloned())
        }
        r => {
            let want = if r.starts_with("r-") { r.to_string() } else { format!("r-{r}") };
            let hits: Vec<&Stored> = all.iter().filter(|s| s.id.starts_with(&want)).collect();
            match hits.as_slice() {
                [one] => Some((*one).clone()),
                [] => None,
                more => {
                    return Err(format!(
                        "`run:{r}` names {} runs: {}",
                        more.len(),
                        more.iter().map(|s| s.id.as_str()).collect::<Vec<_>>().join(", ")
                    ));
                }
            }
        }
    };
    pick.ok_or_else(|| format!("no run `run:{reference}`; {} recorded (`heather show runs` lists them)", all.len()))
}

/// The raw JSON text of a top-level field of one flat JSON object line:
/// a number as written, a string unquoted and unescaped, `null` as none. Enough for the
/// records' own objects, which this module wrote.
pub fn field(obj: &str, name: &str) -> Option<String> {
    let key = format!("\"{name}\":");
    let mut at = 0;
    // A key at nesting depth one, outside strings.
    let bytes = obj.as_bytes();
    let mut depth = 0i32;
    let mut in_str = false;
    let mut escaped = false;
    while at < bytes.len() {
        let c = bytes[at];
        if in_str {
            if escaped {
                escaped = false;
            } else if c == b'\\' {
                escaped = true;
            } else if c == b'"' {
                in_str = false;
            }
            at += 1;
            continue;
        }
        if c == b'"' && depth == 1 && obj[at..].starts_with(&key) {
            let value = value_at(&obj[at + key.len()..]);
            return (value != "null").then_some(value);
        }
        match c {
            b'"' => in_str = true,
            b'{' | b'[' => depth += 1,
            b'}' | b']' => depth -= 1,
            _ => {}
        }
        at += 1;
    }
    None
}

/// The elements of a JSON array's text, each as its own raw JSON text.
pub fn elements(array: &str) -> Vec<String> {
    let Some(mut rest) = array.trim().strip_prefix('[').and_then(|r| r.strip_suffix(']')) else { return Vec::new() };
    let mut out = Vec::new();
    loop {
        rest = rest.trim_start();
        if rest.is_empty() {
            return out;
        }
        let one = if rest.starts_with('"') { raw_string(rest) } else { value_at(rest) };
        rest = rest[one.len()..].trim_start();
        out.push(one);
        rest = rest.strip_prefix(',').unwrap_or(rest);
    }
}

/// A JSON string's text, quotes and escapes included, at the start of `text`.
fn raw_string(text: &str) -> String {
    let mut escaped = false;
    for (i, c) in text.char_indices().skip(1) {
        if escaped {
            escaped = false;
        } else if c == '\\' {
            escaped = true;
        } else if c == '"' {
            return text[..=i].to_string();
        }
    }
    text.to_string()
}

/// A JSON value's text with a string's quotes and escapes taken off.
pub fn unquote(text: &str) -> String {
    value_at(text)
}

/// The value at the start of `text`: a string's contents, or any other
/// value's text up to its end.
fn value_at(text: &str) -> String {
    let text = text.trim_start();
    if let Some(rest) = text.strip_prefix('"') {
        let mut out = String::new();
        let mut chars = rest.chars();
        while let Some(c) = chars.next() {
            match c {
                '"' => break,
                '\\' => match chars.next() {
                    Some('n') => out.push('\n'),
                    Some('t') => out.push('\t'),
                    Some('r') => out.push('\r'),
                    Some('u') => {
                        let hex: String = chars.by_ref().take(4).collect();
                        if let Some(ch) = u32::from_str_radix(&hex, 16).ok().and_then(char::from_u32) {
                            out.push(ch);
                        }
                    }
                    Some(other) => out.push(other),
                    None => break,
                },
                c => out.push(c),
            }
        }
        return out;
    }
    let mut depth = 0i32;
    let mut in_str = false;
    let mut escaped = false;
    for (i, c) in text.char_indices() {
        if in_str {
            if escaped {
                escaped = false;
            } else if c == '\\' {
                escaped = true;
            } else if c == '"' {
                in_str = false;
            }
            continue;
        }
        match c {
            '"' => in_str = true,
            '{' | '[' => depth += 1,
            '}' | ']' if depth > 0 => depth -= 1,
            ',' | '}' | ']' if depth == 0 => return text[..i].trim().to_string(),
            _ => {}
        }
    }
    text.trim().to_string()
}

/// What `@failed` stands for: the targets the last `check` refused, and
/// the declarations its errors were inside (`mod::name`), where every error
/// was inside one.
#[derive(Debug, PartialEq, Eq)]
pub struct Failed {
    pub id: String,
    pub targets: Vec<String>,
    pub decls: Option<Vec<String>>,
}

/// Reads the last `check` record for `@failed`.
pub fn failed(cwd: &Path) -> Result<Failed, String> {
    let all = list(cwd)?;
    // `goals` is a check that prints differently. A check of `-e` or stdin
    // source alone is passed over: no file holds what it checked, so it is
    // not what a later `@failed` can mean.
    let checks: Vec<&Stored> =
        all.iter().rev().filter(|s| matches!(s.cmd_field("command").as_deref(), Some("check" | "goals"))).collect();
    let scratch_only = |s: &Stored| {
        let paths = s.verdict_paths();
        !paths.is_empty() && paths.iter().all(|p| p.starts_with('<'))
    };
    let Some(last) = checks.iter().copied().find(|s| !scratch_only(s)) else {
        return Err(match checks.first() {
            None => "`@failed` reads the last `check` (or `goals`) run, and none is recorded here".into(),
            Some(_) => "`@failed` reads the last `check` of files, and every recorded check here was of `-e` or stdin source, which no file holds".into(),
        });
    };
    let run_cwd = last.cmd_field("cwd").map(PathBuf::from).unwrap_or_default();
    let here = std::env::current_dir().unwrap_or_default();
    let place = |shown: &str| {
        let p = Path::new(shown);
        if p.is_absolute() || run_cwd == here || run_cwd.as_os_str().is_empty() {
            shown.to_string()
        } else {
            run_cwd.join(p).display().to_string()
        }
    };
    let mut targets = Vec::new();
    let mut scratch = None;
    let mut decls: Option<Vec<String>> = Some(Vec::new());
    for line in last.events().lines() {
        match field(line, "event").as_deref() {
            Some("verdict") if field(line, "status").as_deref() == Some("failed") => {
                // `<-e>` and `<stdin>` were checked from text no file holds.
                match field(line, "path") {
                    Some(path) if path.starts_with('<') => scratch = Some(path),
                    Some(path) => targets.push(place(&path)),
                    None => {}
                }
            }
            Some("diagnostic") if field(line, "severity").as_deref() == Some("error") => {
                match (field(line, "decl"), field(line, "module")) {
                    (Some(decl), Some(module)) => {
                        if let Some(list) = decls.as_mut() {
                            let name = format!("{module}::{decl}");
                            if !list.contains(&name) {
                                list.push(name);
                            }
                        }
                    }
                    _ => decls = None,
                }
            }
            _ => {}
        }
    }
    if let (true, Some(shown)) = (targets.is_empty(), scratch) {
        return Err(format!("the last `check` ({}) refused only `{shown}`, which no file holds: give the source again", last.id));
    }
    if targets.is_empty() {
        let how = if last.end.is_none() { " (it did not finish)" } else { "" };
        return Err(format!("the last `check` ({}) refused nothing{how}", last.id));
    }
    let decls = decls.filter(|d| !d.is_empty());
    Ok(Failed { id: last.id.clone(), targets, decls })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_are_read_from_one_line() {
        let line = r#"{"v":1,"event":"diagnostic","goals":[{"name":"x","context":[]}],"message":"a \"b\"\nc","n":12,"decl":null}"#;
        assert_eq!(field(line, "event").as_deref(), Some("diagnostic"));
        assert_eq!(field(line, "message").as_deref(), Some("a \"b\"\nc"));
        assert_eq!(field(line, "n").as_deref(), Some("12"));
        assert_eq!(field(line, "decl"), None);
        // A nested object's keys are not the line's.
        assert_eq!(field(line, "name"), None);
        assert_eq!(field(line, "goals").as_deref(), Some(r#"[{"name":"x","context":[]}]"#));
    }

    #[test]
    fn arrays_split_into_their_elements() {
        assert_eq!(elements(r#"["a,b", "c\"]", 3, {"x":[1,2]}]"#), vec![r#""a,b""#, r#""c\"]""#, "3", r#"{"x":[1,2]}"#]);
        assert_eq!(unquote(r#""c\"]""#), "c\"]");
        assert!(elements("[]").is_empty());
    }
}
