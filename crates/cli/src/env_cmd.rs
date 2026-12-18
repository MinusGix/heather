//! `heather env`: the settings a run here would take, and where each comes
//! from (docs/infrastructure/cli-design.md §5.3).
//!
//! The question the table answers is the one two transcripts with the same
//! command line could not: what else was this run under? So every row
//! names its source — a flag, a variable, the workspace's
//! `.heather/config.toml`, the user's `~/.heather/config.toml` or the
//! built-in default — and a `-Z` switch or a trace in effect is a row too.
//! The variables the spec declares (`heather help env`) and this process
//! has set are listed after the settings, with what each can change.

use std::path::Path;
use std::process::ExitCode;

use heather_cli::args::json;
use heather_cli::args::Effect;
use heather_cli::args::spec;
use heather_cli::config;

use crate::{daemon, limits};

/// One row: a setting, its value, where the value came from.
struct Row {
    name: String,
    value: String,
    source: String,
    /// `selects`/`weakens` for what changes a verdict's meaning.
    effect: Option<Effect>,
}

fn row(name: impl Into<String>, value: impl Into<String>, source: impl Into<String>) -> Row {
    Row { name: name.into(), value: value.into(), source: source.into(), effect: None }
}

pub(crate) fn run(args: &[String]) -> ExitCode {
    let json_out = args.iter().any(|a| a == "--json");
    let cwd = std::env::current_dir().unwrap_or_default();
    match rows(&cwd) {
        Ok(rows) => {
            if json_out {
                print_json(&rows);
            } else {
                print_table(&rows);
            }
            ExitCode::SUCCESS
        }
        Err(msg) => {
            eprintln!("{}: {msg}", crate::color::error_label(crate::color::stderr_enabled()));
            ExitCode::from(2)
        }
    }
}

fn rows(cwd: &Path) -> Result<Vec<Row>, String> {
    let ws = config::discover(cwd).map_err(|e| e.message)?;
    let proj = heather_cli::project::discover(cwd).map_err(|e| e.message)?;
    let file_pin = heather_cli::toolchain::read_toolchain_file(cwd).map_err(|e| e.message)?;
    let lib_root = heather_cli::toolchain::discover_lib_root(cwd, true);
    let user = config::user().map_err(|e| e.message)?;
    let ws_file = |table: &str| ws.as_ref().map(|w| format!("{} [{table}]", w.file.display())).unwrap_or_default();
    let mut out = Vec::new();

    out.push(match &proj {
        Some(p) => row("project", format!("{} ({})", p.name, p.version), p.file.display().to_string()),
        None => row("project", "none", format!("no {} above {}", heather_cli::project::FILE, cwd.display())),
    });

    let cur_ver = heather_cli::toolchain::Version::current();
    match (proj.as_ref().and_then(|p| p.heather.as_deref().map(|v| (p.file.as_path(), v))), file_pin.as_ref().map(|(f, v)| (f.as_path(), v.as_str()))) {
        (None, None) => out.push(row("toolchain-pin", format!("none (running {cur_ver})"), "default")),
        (pp, fp) => {
            let status = match heather_cli::toolchain::check_version_pin(pp, fp, cur_ver) {
                Ok(()) => format!("ok (running {cur_ver})"),
                Err(e) => format!("MISMATCH: {}", e.message),
            };
            let src = match (pp, fp) {
                (Some((pf, _)), Some((tf, _))) => format!("{} and {}", pf.display(), tf.display()),
                (Some((pf, _)), None) => pf.display().to_string(),
                (None, Some((tf, _))) => tf.display().to_string(),
                (None, None) => unreachable!(),
            };
            out.push(row("toolchain-pin", status, src));
        }
    }

    out.push(match &lib_root {
        Some(r) => row("lib-root", r.root.display().to_string(), r.source.describe().to_string()),
        None => row("lib-root", "none", "set HEATHER_LIB_DIR or install under <prefix>/share/heather/lib"),
    });

    out.push(match &ws {
        Some(w) => row("workspace", w.root.display().to_string(), w.file.display().to_string()),
        None => row("workspace", "none", format!("no {} above {}", config::FILE, cwd.display())),
    });

    let search = match &proj {
        Some(p) => (p.search_roots(cwd, ws.as_ref()), format!("{} + toolchain", p.file.display())),
        None => match ws.as_ref().and_then(|w| w.search.clone()) {
            Some(dirs) => (dirs, ws_file("paths")),
            None => (
                config::default_search(cwd, None),
                lib_root.as_ref().map(|r| r.source.describe().to_string()).unwrap_or_else(|| "default: lib/std and lib under the working directory".to_string()),
            ),
        },
    };
    let shown: Vec<String> = search.0.iter().map(|p| p.display().to_string()).collect();
    out.push(row("search-path", if shown.is_empty() { "(empty)".into() } else { shown.join(", ") }, search.1));

    // What this process chose as it started (`heather env --limits …`
    // shows the flag's), which a `check` here would choose alike.
    let (lim, source) = match limits::chosen() {
        Some(chosen) => chosen.clone(),
        None => limits::resolve(None, "check", cwd)?,
    };
    let source = match source {
        limits::Source::Flag => "--limits".to_string(),
        limits::Source::Env => "HEATHER_LIMITS".to_string(),
        limits::Source::Workspace(_) => format!("{} (daemon and watch: core only)", ws_file("defaults")),
        limits::Source::Inherited => format!("inherited from the heather that started this one ({})", limits::INHERITED),
        limits::Source::None => "default: none".to_string(),
    };
    out.push(row("limits", lim.spec(), source));

    let kw = match std::env::var("HEATHER_KERNEL_WORKERS") {
        Ok(v) => row("kernel-workers", v, "HEATHER_KERNEL_WORKERS"),
        Err(_) => match ws.as_ref().and_then(|w| w.defaults.kernel_workers) {
            Some(n) => row("kernel-workers", n.to_string(), ws_file("defaults")),
            None => row("kernel-workers", heather_elab::DEFAULT_KERNEL_WORKERS.to_string(), "default"),
        },
    };
    out.push(kw);

    let format = match (ws.as_ref().and_then(|w| w.defaults.format.clone()), user.as_ref().and_then(|u| u.format.clone())) {
        (Some(f), _) => row("format", f, ws_file("defaults")),
        (None, Some(f)) => row("format", f, format!("{} [defaults]", user.as_ref().unwrap().file.display())),
        (None, None) => row("format", "human", "default"),
    };
    out.push(format);
    if let Some(m) = ws.as_ref().and_then(|w| w.defaults.max_output.clone()) {
        out.push(row("max-output", m, ws_file("defaults")));
    }

    let cache = heather_cache::default_dir();
    out.push(row(
        "cache-dir",
        cache.display().to_string(),
        heather_cache::default_dir_source(),
    ));
    let exe = std::env::current_exe().ok();
    if let Some(ro) = heather_cli::toolchain::discover_toolchain_cache(exe.as_deref()) {
        out.push(row("toolchain-cache", ro.display().to_string(), "installed layout (<exe>/../share/heather/cache)"));
    }

    let socket = daemon::default_socket_path();
    let daemon_source = if std::env::var("HEATHER_DAEMON_SOCKET").is_ok_and(|v| !v.is_empty()) { "HEATHER_DAEMON_SOCKET" } else { "default" };
    let daemon_value = if daemon::env_disables_daemon() {
        "off".to_string()
    } else if socket.exists() {
        format!("socket {} (present)", socket.display())
    } else {
        format!("socket {} (none running)", socket.display())
    };
    out.push(row("daemon", daemon_value, daemon_source));

    let mut profiles: Vec<String> = config::BUILTIN_PROFILES.iter().map(|(n, _, _)| n.to_string()).collect();
    if let Some(w) = &ws {
        profiles.extend(w.profiles.iter().map(|p| p.name.clone()));
    }
    out.push(row("profiles", profiles.join(", "), if ws.as_ref().is_some_and(|w| !w.profiles.is_empty()) { "built-in and the workspace's" } else { "built-in" }));
    if let Some(w) = ws.as_ref().filter(|w| !w.tasks.is_empty()) {
        let names: Vec<&str> = w.tasks.iter().map(|t| t.name.as_str()).collect();
        out.push(row("tasks", names.join(", "), ws_file("x")));
    }

    for z in heather_cli::switches::in_effect() {
        let mut r = row(format!("-Z {}", z.name), z.value.clone(), z.from);
        r.effect = Some(Effect::Selects);
        out.push(r);
    }
    for (name, value) in heather_cli::switches::traces_in_effect() {
        let var = spec::TRACES.iter().find(|t| t.name == name).map_or("", |t| t.var);
        out.push(row(format!("trace {name}"), value, var));
    }

    // Every other declared variable this process has, with what it can do.
    let shown_vars: Vec<&str> = spec::Z_SWITCHES.iter().map(|s| s.var)
        .chain(spec::TRACES.iter().map(|t| t.var))
        .chain(["HEATHER_LIMITS", "HEATHER_KERNEL_WORKERS", "HEATHER_CACHE_DIR", "HEATHER_DAEMON_SOCKET", "HEATHER_TRACE", limits::INHERITED])
        .collect();
    for v in spec::ENV.iter().filter(|v| !shown_vars.contains(&v.name)) {
        if let Ok(value) = std::env::var(v.name) {
            let mut r = row(format!("env {}", v.name), value, "environment");
            r.effect = Some(v.effect);
            out.push(r);
        }
    }
    Ok(out)
}

fn print_table(rows: &[Row]) {
    let name_w = rows.iter().map(|r| r.name.chars().count()).max().unwrap_or(0);
    let value_w = rows.iter().map(|r| r.value.chars().count()).max().unwrap_or(0).min(60);
    for r in rows {
        let mark = match r.effect {
            Some(Effect::Selects | Effect::Weakens) => "   <- changes what a verdict means",
            _ => "",
        };
        println!("{:<name_w$}  {:<value_w$}  {}{mark}", r.name, r.value, r.source);
    }
}

/// The rows as a JSON array, for a run record's `cmd.json`: what else the
/// recorded run was under. Empty where the configuration cannot be read
/// (the run itself then refuses it).
pub(crate) fn settings_json(cwd: &Path) -> String {
    rows(cwd).map_or_else(|_| json::array(std::iter::empty::<String>()), |rows| rows_json(&rows))
}

fn rows_json(rows: &[Row]) -> String {
    json::array(rows.iter().map(|r| {
        json::object(&[
            ("name", json::string(&r.name)),
            ("value", json::string(&r.value)),
            ("source", json::string(&r.source)),
            ("effect", r.effect.map_or_else(json::null, |e| json::string(e.as_str()))),
        ])
    }))
}

fn print_json(rows: &[Row]) {
    println!("{}", json::object(&[("schema", json::number(1)), ("settings", rows_json(rows))]));
}
