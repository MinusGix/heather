//! `heather show`: a run's record, printed again (docs/infrastructure/cli-design.md §6.5).
//!
//! `heather show run:last` renders the recorded event stream in any format,
//! unbounded: what `--max-output` held back is there, and so is what the
//! run printed in another format. `run:last#d3` is one diagnostic,
//! `run:last#goals` the open goals of every refusal that left some;
//! `run:last#timings` reads the attribution table the run wrote, if it was
//! asked for one. Nothing is checked again: a record is what the run said.

use std::path::Path;
use std::process::ExitCode;

use heather_cli::args::json;
use heather_cli::runs::{self, field, Stored};

use crate::color;

/// What to print of a record.
enum Part {
    All,
    Diagnostic(String),
    Goals,
    Timings,
    /// The per-module notices of stale images the run counted in one line.
    Cache,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Format {
    Human,
    Short,
    Json,
}

fn refuse(code: &str, message: &str, helps: &[String]) -> ExitCode {
    let mut text = format!("error[{code}]: {message}\n");
    for h in helps {
        text.push_str(&format!("  = help: {h}\n"));
    }
    eprint!("{}", color::cli_error(&text, color::stderr_enabled()));
    ExitCode::from(2)
}

pub(crate) fn run(args: &[String]) -> ExitCode {
    let matches = match heather_cli::args::read(vec![&heather_cli::args::spec::SHOW], args) {
        Ok(m) => m,
        Err(e) => return refuse(e.code, &e.message, &e.helps),
    };
    let mut format = Format::Human;
    let mut top = 20usize;
    let mut all_warnings = false;
    let mut target = None;
    for item in &matches.items {
        match item {
            heather_cli::args::Item::Positional(p) => target = Some(p.clone()),
            heather_cli::args::Item::DoubleDash => {}
            heather_cli::args::Item::Flag { flag, value } => {
                let value = value.as_deref().unwrap_or("");
                match flag.name {
                    "--format" => {
                        format = match value {
                            "human" => Format::Human,
                            "short" => Format::Short,
                            "json" => Format::Json,
                            other => return refuse("cli/unexpected-value", &format!("`--format {other}`: the formats are `human`, `short` and `json`"), &[]),
                        }
                    }
                    "--json" => format = Format::Json,
                    "--all-warnings" => all_warnings = true,
                    "--top" => match value.parse::<usize>() {
                        Ok(n) if n > 0 => top = n,
                        _ => return refuse("cli/unexpected-value", "`--top` needs a positive integer", &[]),
                    },
                    _ => {}
                }
            }
        }
    }
    let cwd = std::env::current_dir().unwrap_or_default();
    let target = target.unwrap_or_else(|| "run:last".to_string());
    if target == "runs" {
        return list(&cwd, format);
    }
    let Some(reference) = target.strip_prefix("run:") else {
        return refuse(
            "cli/unknown-run",
            &format!("`{target}` is not something `show` prints"),
            &["`heather show run:last` (or `run:-2`, `run:r-7f3a`, `run:last#d3`), or `heather show runs`".into()],
        );
    };
    let (reference, part) = match reference.split_once('#') {
        None => (reference, Part::All),
        Some((r, "goals")) => (r, Part::Goals),
        Some((r, "timings")) => (r, Part::Timings),
        Some((r, "cache")) => (r, Part::Cache),
        Some((r, d)) if d.starts_with('d') && d[1..].parse::<usize>().is_ok() => (r, Part::Diagnostic(d.to_string())),
        Some((_, other)) => {
            return refuse(
                "cli/unknown-run",
                &format!("`#{other}` names nothing in a run"),
                &["`#d3` is one diagnostic (the `(d3)` a short line ends with), `#goals` every open goal, `#timings` the run's timings, `#cache` each module the run replayed from a stale image".into()],
            );
        }
    };
    let stored = match runs::find(&cwd, if reference.is_empty() { "last" } else { reference }) {
        Ok(s) => s,
        Err(msg) => return refuse("cli/unknown-run", &msg, &[]),
    };
    if let Part::Timings = part {
        return show_timings(&stored, top, format);
    }
    show(&stored, &part, format, all_warnings)
}

/// `heather show runs`: every record, oldest first, with the reference that
/// names it.
fn list(cwd: &Path, format: Format) -> ExitCode {
    let all = match runs::list(cwd) {
        Ok(all) => all,
        Err(msg) => return refuse("cli/unknown-run", &msg, &[]),
    };
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_millis());
    let n = all.len();
    for (i, s) in all.iter().enumerate() {
        let back = n - i;
        let reference = if back == 1 { "last".to_string() } else { format!("-{back}") };
        let argv = s.cmd_field("argv").map(|a| words(&a)).unwrap_or_default();
        let typed = s.typed();
        if format == Format::Json {
            println!(
                "{}",
                json::object(&[
                    ("id", json::string(&s.id)),
                    ("ref", json::string(&format!("run:{reference}"))),
                    ("argv", json::strings(argv.iter().map(String::as_str))),
                    ("typed", json::strings(typed.iter().map(String::as_str))),
                    ("started_ms", s.started_ms.to_string()),
                    ("exit", s.exit().map_or_else(json::null, |e| json::number(e as usize))),
                    ("end_code", s.end.as_deref().and_then(|e| field(e, "code")).map_or_else(json::null, |c| json::string(&c))),
                ])
            );
            continue;
        }
        let exit = match (s.exit(), s.end.as_deref().and_then(|e| field(e, "code"))) {
            (Some(e), Some(code)) => format!("exit {e} ({code})"),
            (Some(e), None) => format!("exit {e}"),
            (None, _) => "did not finish".to_string(),
        };
        println!("{:<6} {}  {:>9}  {:<16} heather {}", reference, s.id, age(now.saturating_sub(s.started_ms)), exit, shell_line(&typed));
    }
    if n == 0 && format != Format::Json {
        println!("no run is recorded here yet");
    }
    ExitCode::SUCCESS
}

fn age(ms: u128) -> String {
    let s = ms / 1000;
    match s {
        0..60 => format!("{s}s ago"),
        60..3600 => format!("{}m ago", s / 60),
        3600..86400 => format!("{}h ago", s / 3600),
        _ => format!("{}d ago", s / 86400),
    }
}

/// The strings of a JSON array of strings.
fn words(array: &str) -> Vec<String> {
    runs::elements(array).iter().map(|w| runs::unquote(w)).collect()
}

fn show(stored: &Stored, part: &Part, format: Format, all_warnings: bool) -> ExitCode {
    let events = stored.events();
    let mut found = false;
    for line in events.lines() {
        let event = field(line, "event");
        // As the run printed it: an imported module's warning only with
        // `--all-warnings` (or by its id).
        let imported_warning =
            field(line, "import").as_deref() == Some("true") && field(line, "severity").as_deref() == Some("warning");
        // The run printed one line for these, its last notice.
        let stale = field(line, "cache").as_deref() == Some("stale");
        let wanted = match (part, event.as_deref()) {
            (Part::All, _) => (all_warnings || !imported_warning) && !stale,
            (Part::Cache, _) => stale,
            (Part::Diagnostic(id), Some("diagnostic")) => field(line, "id").as_deref() == Some(id.as_str()),
            (Part::Goals, Some("diagnostic")) => field(line, "goals").is_some(),
            (Part::Timings, _) => false,
            _ => false,
        };
        if !wanted {
            continue;
        }
        found = true;
        match format {
            Format::Json => println!("{line}"),
            Format::Human => human(line, event.as_deref(), part),
            Format::Short => short(line, event.as_deref()),
        }
    }
    match part {
        Part::All => {
            if format != Format::Json {
                footer(stored);
            }
            ExitCode::SUCCESS
        }
        _ if found => ExitCode::SUCCESS,
        Part::Diagnostic(id) => refuse("cli/unknown-run", &format!("run {} has no diagnostic `{id}`", stored.id), &[]),
        Part::Goals => {
            if format != Format::Json {
                println!("run {} left no open goals", stored.id);
            }
            ExitCode::SUCCESS
        }
        Part::Cache => {
            if format != Format::Json {
                println!("run {} replayed no stale image", stored.id);
            }
            ExitCode::SUCCESS
        }
        Part::Timings => unreachable!("printed by `show_timings`"),
    }
}

/// The record's last line: whose run it was and how it ended.
fn footer(stored: &Stored) {
    let argv = stored.typed();
    let ended = match (stored.exit(), stored.end.as_deref().and_then(|e| field(e, "code"))) {
        (Some(e), Some(code)) => format!("exit {e}, stopped: {code}"),
        (Some(e), None) => format!("exit {e}"),
        (None, _) => "it did not finish (stopped from outside)".to_string(),
    };
    println!("run {}: heather {} — {ended}", stored.id, shell_line(&argv));
}

fn human(line: &str, event: Option<&str>, part: &Part) {
    match event {
        Some("diagnostic") => {
            if matches!(part, Part::Goals) {
                goals(line);
                return;
            }
            let rendered = field(line, "rendered").unwrap_or_default();
            let id = field(line, "id").unwrap_or_default();
            print!("{rendered}");
            if !rendered.ends_with('\n') {
                println!();
            }
            let mut tail = vec![id];
            if let (Some(m), Some(d)) = (field(line, "module"), field(line, "decl")) {
                tail.push(format!("in {m}::{d}"));
            }
            println!("  = {}\n", tail.join(", "));
        }
        Some("notice") => println!("{}", field(line, "text").unwrap_or_default()),
        Some("verdict") => {
            let text = field(line, "line").unwrap_or_default();
            match counts(line) {
                Some(c) => println!("{text} — {c}"),
                None => println!("{text}"),
            }
        }
        _ => {}
    }
}

/// `1 error, 2 warnings` for a verdict with any.
fn counts(line: &str) -> Option<String> {
    let n = |k: &str| field(line, k).and_then(|v| v.parse::<usize>().ok()).unwrap_or(0);
    let (e, w) = (n("errors"), n("warnings"));
    let mut parts = Vec::new();
    if e > 0 {
        parts.push(format!("{e} error{}", if e == 1 { "" } else { "s" }));
    }
    if w > 0 {
        parts.push(format!("{w} warning{}", if w == 1 { "" } else { "s" }));
    }
    (!parts.is_empty()).then(|| parts.join(", "))
}

fn goals(line: &str) {
    let at = match (field(line, "file"), field(line, "line"), field(line, "col")) {
        (Some(f), Some(l), Some(c)) => format!("{f}:{l}:{c}"),
        (Some(f), _, _) => f,
        _ => String::new(),
    };
    let id = field(line, "id").unwrap_or_default();
    let Some(list) = field(line, "goals") else { return };
    for goal in runs::elements(&list) {
        let decl = field(&goal, "decl").unwrap_or_default();
        println!("{at}: in `{decl}` ({id})");
        println!("  ?{} : {}", field(&goal, "name").unwrap_or_default(), field(&goal, "statement").unwrap_or_default());
        for hyp in field(&goal, "context").map(|c| runs::elements(&c)).unwrap_or_default() {
            println!("      {} : {}", field(&hyp, "name").unwrap_or_default(), field(&hyp, "type").unwrap_or_default());
        }
        println!();
    }
}

fn short(line: &str, event: Option<&str>) {
    match event {
        Some("diagnostic") => {
            let at = match (field(line, "file"), field(line, "line"), field(line, "col")) {
                (Some(f), Some(l), Some(c)) => format!("{f}:{l}:{c}: "),
                (Some(f), _, _) => format!("{f}: "),
                _ => String::new(),
            };
            let summary = field(line, "summary")
                .or_else(|| field(line, "message").map(|m| m.lines().next().unwrap_or("").to_string()))
                .unwrap_or_default();
            println!(
                "{at}{}[{}]: {summary} ({})",
                field(line, "severity").unwrap_or_default(),
                field(line, "code").unwrap_or_default(),
                field(line, "id").unwrap_or_default(),
            );
        }
        Some("notice") => println!("{}", field(line, "text").unwrap_or_default()),
        Some("verdict") => {
            let text = field(line, "line").unwrap_or_default();
            match counts(line) {
                Some(c) => println!("{text} — {c}"),
                None => println!("{text}"),
            }
        }
        _ => {}
    }
}

/// `#timings`: the slowest declarations of the table the run wrote, and
/// the ones still running if it was stopped.
fn show_timings(stored: &Stored, top: usize, format: Format) -> ExitCode {
    let Some(path) = stored.cmd_field("timings") else {
        return refuse(
            "cli/unknown-run",
            &format!("run {} wrote no timings table", stored.id),
            &["a run given `--timings <file.tsv>` records where its table is".into()],
        );
    };
    let path = std::path::PathBuf::from(path);
    let table = match std::fs::read_to_string(&path) {
        Ok(t) => t,
        Err(e) => return refuse("cli/unknown-run", &format!("run {}'s table {}: {e}", stored.id, path.display()), &[]),
    };
    let mut rows = items(&table);
    rows.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
    let open = path.with_extension("open.tsv");
    let running = std::fs::read_to_string(&open).map(|t| items(&t)).unwrap_or_default();
    if format == Format::Json {
        let row = |(name, scope, total, gate): &(String, String, u128, u128), state: &str| {
            json::object(&[
                ("item", json::string(name)),
                ("scope", json::string(scope)),
                ("total_ns", total.to_string()),
                ("kernel_gate_ns", gate.to_string()),
                ("state", json::string(state)),
            ])
        };
        for r in rows.iter().take(top) {
            println!("{}", row(r, "closed"));
        }
        for r in &running {
            println!("{}", row(r, "open"));
        }
        return ExitCode::SUCCESS;
    }
    println!("{:>10}  {:>10}  item", "total ms", "gate ms");
    for (name, _, total, gate) in rows.iter().take(top) {
        println!("{:>10.1}  {:>10.1}  {name}", *total as f64 / 1e6, *gate as f64 / 1e6);
    }
    for (name, _, total, _) in &running {
        println!("{:>10.1}  {:>10}  {name}  (still running when the run stopped)", *total as f64 / 1e6, "—");
    }
    println!("table: {} ({} items; `scripts/timings` reads every column)", path.display(), rows.len());
    ExitCode::SUCCESS
}

/// The item rows of a timings table, by column name: `module::item`, the
/// scope, `total_ns`, `kernel_gate_ns`.
fn items(table: &str) -> Vec<(String, String, u128, u128)> {
    let mut lines = table.lines();
    let Some(header) = lines.next() else { return Vec::new() };
    let cols: Vec<&str> = header.split('\t').collect();
    let at = |name: &str| cols.iter().position(|c| *c == name);
    let (Some(scope), Some(module), Some(item), Some(total)) = (at("scope"), at("module"), at("item"), at("total_ns")) else {
        return Vec::new();
    };
    let gate = at("kernel_gate_ns");
    lines
        .filter_map(|l| {
            let cells: Vec<&str> = l.split('\t').collect();
            if cells.get(scope) != Some(&"item") {
                return None;
            }
            let num = |i: Option<usize>| i.and_then(|i| cells.get(i)).and_then(|v| v.parse::<u128>().ok()).unwrap_or(0);
            let name = format!("{}::{}", cells.get(module)?, cells.get(item)?);
            Some((name, cells[scope].to_string(), num(Some(total)), num(gate)))
        })
        .collect()
}

/// A recorded command line as a shell would take it back: a word with a
/// space or a shell character in it is quoted.
fn shell_line(argv: &[String]) -> String {
    argv.iter()
        .map(|w| {
            let plain = !w.is_empty() && w.chars().all(|c| c.is_alphanumeric() || "-_./:=,@%+#".contains(c));
            if plain { w.clone() } else { format!("'{}'", w.replace('\'', "'\\''")) }
        })
        .collect::<Vec<_>>()
        .join(" ")
}
